module
public import proofs.SharedResourceRealizations.Source

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

def perturbState {I : Type*} (x h : State I) : State I :=
  ⟨fun i => x.A i+h.A i,fun i => x.B i+h.B i,x.z+h.z,x.H+h.H⟩

/-- The actual Jacobian applied to a perturbation, before any homogeneous
specialization or coordinate change. -/
noncomputable def jacobianAction {I : Type*} [Fintype I]
    (p : Rates I) (x h : State I) : State I :=
  ⟨fun i => (-2-4*p.e i*x.A i)*h.A i+(x.z+2*p.e i)*h.B i+x.B i*h.z,
   fun i => (1+2*p.e i*x.A i)*h.A i-(1+x.z+p.e i)*h.B i-x.B i*h.z,
   (∑ i, (h.A i-x.z*h.B i))+(-(∑ i,x.B i)-p.u-4*p.v*x.z)*h.z+3*h.H,
   (p.u+2*p.v*x.z)*h.z-(2+p.d)*h.H⟩

/-- The exact quadratic remainder of the original polynomial vector field. -/
noncomputable def quadraticRemainder {I : Type*} [Fintype I]
    (p : Rates I) (h : State I) : State I :=
  ⟨fun i => h.B i*h.z-2*p.e i*h.A i^2,
   fun i => -h.B i*h.z+p.e i*h.A i^2,
   -(∑ i,h.B i*h.z)-2*p.v*h.z^2,p.v*h.z^2⟩

/-- A complete, exact first-order expansion of equations (1)-(4). The
Fréchet derivative and norm estimate are separate subsequent bridges. -/
theorem field_taylor_exact {I : Type*} [Fintype I]
    (p : Rates I) (x h : State I) :
    (∀ i, fA p (perturbState x h) i=fA p x i+
      (jacobianAction p x h).A i+(quadraticRemainder p h).A i) ∧
    (∀ i, fB p (perturbState x h) i=fB p x i+
      (jacobianAction p x h).B i+(quadraticRemainder p h).B i) ∧
    fZ p (perturbState x h)=fZ p x+(jacobianAction p x h).z+(quadraticRemainder p h).z ∧
    fH p (perturbState x h)=fH p x+(jacobianAction p x h).H+(quadraticRemainder p h).H := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    dsimp [fA,perturbState,jacobianAction,quadraticRemainder]
    ring
  · intro i
    dsimp [fB,perturbState,jacobianAction,quadraticRemainder]
    ring
  · dsimp [fZ,perturbState,jacobianAction,quadraticRemainder]
    simp only [add_mul,mul_add,sub_mul,neg_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_mul]
    simp_rw [mul_comm (x.z)]
    ring
  · dsimp [fH,perturbState,jacobianAction,quadraticRemainder]
    ring

end SharedResourceDynamics
