module
public import proofs.SharedResourceDynamics.LinearCoordinates
public import proofs.SharedResourceDynamics.TaylorAlgebra
public import proofs.SharedResourceDynamics.DynamicsDefinitions
public import proofs.SharedResourceRealizations.ScalarReconstruction
public import proofs.SharedResourceRealizations.HomogeneousHurwitz

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission

def rawState {I : Type*} (h : RawVector I) : State I :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def homogeneousState (I : Type*) (A B z H : ℝ) : State I :=
  ⟨fun _ => A,fun _ => B,z,H⟩

noncomputable def homogeneousRawJacobian {I : Type*} [Fintype I]
    (e u v d A B z : ℝ) (h : RawVector I) : RawVector I :=
  ⟨fun i => (-2-4*e*A)*h.1 i+(z+2*e)*h.2.1 i+B*h.2.2.1,
    fun i => (1+2*e*A)*h.1 i-(1+z+e)*h.2.1 i-B*h.2.2.1,
    (∑ i,(h.1 i-z*h.2.1 i))+(-(Fintype.card I:ℝ)*B-u-4*v*z)*h.2.2.1+3*h.2.2.2,
    (u+2*v*z)*h.2.2.1-(2+d)*h.2.2.2⟩

theorem actual_homogeneous_jacobian {I : Type*} [Fintype I]
    (a b e u v d A B z H : ℝ) (h : RawVector I) :
    jacobianAction (homogeneousRates I a b e u v d) (homogeneousState I A B z H)
      (rawState h)=rawState (homogeneousRawJacobian e u v d A B z h) := by
  simp [jacobianAction,homogeneousRates,homogeneousState,rawState,
    homogeneousRawJacobian,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

noncomputable def transverseA {I : Type*} [Fintype I]
    (w z e : ℝ) (a b : zeroSumSpace I) : zeroSumSpace I :=
  ⟨fun i => -2*(1+w)*a i+(z+2*e)*b i,by
    have ha : (∑ i,a i)=0 := a.property
    have hb : (∑ i,b i)=0 := b.property
    change (∑ i,(-2*(1+w)*a i+(z+2*e)*b i))=0
    simp [Finset.sum_add_distrib,← Finset.mul_sum,ha,hb]⟩

noncomputable def transverseB {I : Type*} [Fintype I]
    (w z e : ℝ) (a b : zeroSumSpace I) : zeroSumSpace I :=
  ⟨fun i => (1+w)*a i-(1+z+e)*b i,by
    have ha : (∑ i,a i)=0 := a.property
    have hb : (∑ i,b i)=0 := b.property
    change (∑ i,((1+w)*a i-(1+z+e)*b i))=0
    simp [Finset.sum_sub_distrib,← Finset.mul_sum,ha,hb]⟩

noncomputable def averageTupleAction (w z e D u t d : ℝ)
    (h : ℝ × (ℝ × (ℝ × ℝ))) : ℝ × (ℝ × (ℝ × ℝ)) :=
  ⟨-2*(1+w)*h.1+(z+2*e)*h.2.1+h.2.2.1,
    (1+w)*h.1-(1+z+e)*h.2.1-h.2.2.1,
    D*h.1-D*z*h.2.1+(-D-u-4*t)*h.2.2.1+3*h.2.2.2,
    (u+2*t)*h.2.2.1-(2+d)*h.2.2.2⟩

def tupleFour (h : ℝ × (ℝ × (ℝ × ℝ))) : Fin 4 → ℝ :=
  ![h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem average_tuple_matrix (w z e D u t d : ℝ) (h : ℝ × (ℝ × (ℝ × ℝ))) :
    tupleFour (averageTupleAction w z e D u t d h)=
      (averageBlock w z e D u t d).mulVec (tupleFour h) := by
  funext i
  fin_cases i <;>
    simp [tupleFour,averageTupleAction,averageBlock,Matrix.mulVec] <;>
    ring

noncomputable def homogeneousBlockJacobian {I : Type*} [Fintype I]
    (e u v d A B z : ℝ) (h : BlockVector I) : BlockVector I :=
  ⟨averageTupleAction (2*e*A) z e ((Fintype.card I:ℝ)*B) u (v*z) d h.1,
    transverseA (2*e*A) z e h.2.1 h.2.2,
    transverseB (2*e*A) z e h.2.1 h.2.2⟩

/-- Reconstruction intertwines the actual Jacobian and the average/zero-sum
blocks. The resource component uses the zero-sum equations, so no duplicate
transverse dimension is introduced. -/
theorem reconstruct_jacobian {I : Type*} [Fintype I]
    (e u v d A B z : ℝ) (h : BlockVector I) :
    homogeneousRawJacobian e u v d A B z (reconstructAverage B h)=
      reconstructAverage B (homogeneousBlockJacobian e u v d A B z h) := by
  have ha : (∑ i,h.2.1 i)=0 := h.2.1.property
  have hb : (∑ i,h.2.2 i)=0 := h.2.2.property
  apply Prod.ext
  · funext i
    dsimp [homogeneousRawJacobian,reconstructAverage,homogeneousBlockJacobian,
      averageTupleAction,transverseA]
    ring
  · apply Prod.ext
    · funext i
      dsimp [homogeneousRawJacobian,reconstructAverage,homogeneousBlockJacobian,
        averageTupleAction,transverseB]
      ring
    · apply Prod.ext
      · simp [homogeneousRawJacobian,reconstructAverage,homogeneousBlockJacobian,
          averageTupleAction,Finset.sum_sub_distrib,Finset.sum_add_distrib,
          ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ha,hb]
        ring
      · dsimp [homogeneousRawJacobian,reconstructAverage,homogeneousBlockJacobian,
          averageTupleAction]
        ring

theorem average_linear_jacobian {I : Type*} [Fintype I] [Nonempty I]
    (e u v d A B z : ℝ) (hB : B ≠ 0) (h : RawVector I) :
    averageLinearEquiv B hB (homogeneousRawJacobian e u v d A B z h)=
      homogeneousBlockJacobian e u v d A B z (averageLinearEquiv B hB h) := by
  apply (averageLinearEquiv B hB).symm.injective
  change reconstructAverage B (scaledAverage B (homogeneousRawJacobian e u v d A B z h))=
    reconstructAverage B (homogeneousBlockJacobian e u v d A B z (scaledAverage B h))
  rw [reconstruct_scaledAverage B hB,← reconstruct_jacobian,reconstruct_scaledAverage B hB]

/-- Homogeneous rates force homogeneous private concentrations at every
positive stationary state. The constants are derived from the scalar
reconstruction, rather than supplied as an extra equilibrium hypothesis. -/
theorem homogeneous_stationary_shape {I : Type*} [Fintype I] [Nonempty I]
    (a b e u v d : ℝ) (hp : (homogeneousRates I a b e u v d).Positive)
    (x : State I) (hx : x.Positive) (hs : Stationary (homogeneousRates I a b e u v d) x) :
    ∃ A B : ℝ,0 < A ∧ 0 < B ∧ x=homogeneousState I A B x.z x.H := by
  let B := (a+2*b)/(x.z+2)
  let A := positiveRoot e (a+b+(e-1)*B)
  have hre := stationary_reconstruction (homogeneousRates I a b e u v d) hp x hx hs
  have hA : x.A=fun _ => A := by
    funext i
    simpa [scalarState,reducedA,privateT,reducedB,homogeneousRates,A,B] using
      congrArg (fun y : State I => y.A i) hre
  have hB : x.B=fun _ => B := by
    funext i
    simpa [scalarState,reducedB,homogeneousRates,B] using
      congrArg (fun y : State I => y.B i) hre
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨A,B,?_,?_,?_⟩
  · simpa [hA] using (hx.1 i).1
  · simpa [hB] using (hx.1 i).2
  · cases x with
    | mk ax bx zx hval =>
      exact congrArg₂ (fun av bv : I → ℝ => (⟨av,bv,zx,hval⟩ : State I)) hA hB

end SharedResourceDynamics
