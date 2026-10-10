module
public import Mathlib

@[expose] public section

namespace SharedResourceRealizations

abbrev Species (I : Type*) := (I × Fin 2) ⊕ Fin 2
abbrev Complex (I : Type*) := (I × Fin 4) ⊕ Fin 4
abbrev Channel (I : Type*) := (I × Fin 8) ⊕ Fin 5

structure Rates (I : Type*) where
  a : I → ℝ
  b : I → ℝ
  e : I → ℝ
  u : ℝ
  v : ℝ
  d : ℝ
def Rates.Positive {I : Type*} (p : Rates I) : Prop :=
  (∀ i, 0 < p.a i ∧ 0 < p.b i ∧ 0 < p.e i) ∧ 0 < p.u ∧ 0 < p.v ∧ 0 < p.d
structure State (I : Type*) where
  A : I → ℝ
  B : I → ℝ
  z : ℝ
  H : ℝ
def State.Positive {I : Type*} (x : State I) : Prop :=
  (∀ i, 0 < x.A i ∧ 0 < x.B i) ∧ 0 < x.z ∧ 0 < x.H
def coordinates {I : Type*} (x : State I) : Species I → ℝ
  | .inl (i,k) => (![x.A i,x.B i] : Fin 2 → ℝ) k
  | .inr k => (![x.z,x.H] : Fin 2 → ℝ) k
def privateExponents : Fin 4 → Fin 2 → ℕ := ![![1,0],![0,1],![0,1],![2,0]]
def privateZ : Fin 4 → ℕ := ![0,0,1,0]
def sharedExponents : Fin 4 → Fin 2 → ℕ := ![![0,0],![1,0],![0,1],![2,0]]
def exponents {I : Type*} [DecidableEq I] : Complex I → Species I → ℕ
  | .inl (i,k), .inl (j,s) => if i=j then privateExponents k s else 0
  | .inl (_,k), .inr s => if s=0 then privateZ k else 0
  | .inr _, .inl _ => 0
  | .inr k, .inr s => sharedExponents k s
noncomputable def complexes {I : Type*} [DecidableEq I] (c : Complex I) (s : Species I) : ℝ := exponents c s
noncomputable def activity {I : Type*} (x : State I) : Complex I → ℝ
  | .inl (i,k) => (![x.A i,x.B i,x.B i*x.z,x.A i^2] : Fin 4 → ℝ) k
  | .inr k => (![1,x.z,x.H,x.z^2] : Fin 4 → ℝ) k
def privateSource {I : Type*} (i : I) : Fin 8 → Complex I :=
  ![.inl (i,0),.inl (i,2),.inr 0,.inl (i,0),.inr 0,.inl (i,1),.inl (i,1),.inl (i,3)]
def privateTarget {I : Type*} (i : I) : Fin 8 → Complex I :=
  ![.inl (i,2),.inl (i,0),.inl (i,0),.inr 0,.inl (i,1),.inr 0,.inl (i,3),.inl (i,1)]
def sharedSource : Fin 5 → Fin 4 := ![1,2,2,3,2]
def sharedTarget : Fin 5 → Fin 4 := ![2,1,3,2,0]
def channelSource {I : Type*} : Channel I → Complex I :=
  Sum.elim (fun ik => privateSource ik.1 ik.2) (fun k => .inr (sharedSource k))
def channelTarget {I : Type*} : Channel I → Complex I :=
  Sum.elim (fun ik => privateTarget ik.1 ik.2) (fun k => .inr (sharedTarget k))
noncomputable def channelRate {I : Type*} (p : Rates I) : Channel I → ℝ :=
  Sum.elim (fun ik => (![1,1,p.a ik.1,1,p.b ik.1,1,p.e ik.1,p.e ik.1] : Fin 8 → ℝ) ik.2)
    (fun k => (![p.u,1,1,p.v,p.d] : Fin 5 → ℝ) k)
noncomputable def coefficient {I : Type*} [DecidableEq I] (p : Rates I) : Complex I → Species I → ℝ
  | .inl (i,k), .inl (j,s) => if i=j then
      (![![-2,1],![2*p.e i,-(1+p.e i)],![1,-1],![-2*p.e i,p.e i]] : Fin 4 → Fin 2 → ℝ) k s else 0
  | .inl (_,k), .inr s => if s=0 then (![1,0,-1,0] : Fin 4 → ℝ) k else 0
  | .inr k, .inl (i,s) => if k=0 then (![p.a i,p.b i] : Fin 2 → ℝ) s else 0
  | .inr k, .inr s => (![![0,0],![-p.u,p.u],![3,-(2+p.d)],![-2*p.v,p.v]] : Fin 4 → Fin 2 → ℝ) k s
noncomputable def sourceDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (s : Species I) : ℝ :=
  ∑ r : Channel I, channelRate p r * activity x (channelSource r) *
    (complexes (channelTarget r) s - complexes (channelSource r) s)
noncomputable def fA {I : Type*} (p : Rates I) (x : State I) (i : I) : ℝ :=
  p.a i-2*x.A i+x.B i*x.z+2*p.e i*(x.B i-x.A i^2)
noncomputable def fB {I : Type*} (p : Rates I) (x : State I) (i : I) : ℝ :=
  p.b i+x.A i-(1+x.z)*x.B i-p.e i*(x.B i-x.A i^2)
noncomputable def fZ {I : Type*} [Fintype I] (p : Rates I) (x : State I) : ℝ :=
  (∑ i, (x.A i-x.B i*x.z))-p.u*x.z+3*x.H-2*p.v*x.z^2
noncomputable def fH {I : Type*} (p : Rates I) (x : State I) : ℝ :=
  p.u*x.z+p.v*x.z^2-(2+p.d)*x.H
def Stationary {I : Type*} [Fintype I] (p : Rates I) (x : State I) : Prop :=
  (∀ i, fA p x i=0 ∧ fB p x i=0) ∧ fZ p x=0 ∧ fH p x=0

theorem activity_monomial {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (c : Complex I) : activity x c = ∏ s, coordinates x s ^ exponents c s := by
  rcases c with ⟨i,k⟩ | k
  · fin_cases k <;> simp [activity, exponents, coordinates, privateExponents, privateZ,
      Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ]
  · fin_cases k <;> simp [activity, exponents, coordinates, sharedExponents,
      Fintype.prod_sum_type, Fin.prod_univ_succ]

theorem coefficient_source {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (s : Species I) :
    (∑ c, activity x c * coefficient p c s) = sourceDerivative p x s := by
  rcases s with ⟨i,k⟩ | k
  · fin_cases k <;> simp [sourceDerivative, activity, coefficient, channelRate,
      channelSource, channelTarget, privateSource, privateTarget, sharedSource, sharedTarget,
      complexes, exponents, privateExponents, privateZ, sharedExponents,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> ring
  · fin_cases k <;> simp [sourceDerivative, activity, coefficient, channelRate,
      channelSource, channelTarget, privateSource, privateTarget, sharedSource, sharedTarget,
      complexes, exponents, privateExponents, privateZ, sharedExponents,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Finset.sum_add_distrib] <;> ring

theorem literal_source_adapter {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) : sourceDerivative p x =
    Sum.elim (fun ik => (![fA p x ik.1,fB p x ik.1] : Fin 2 → ℝ) ik.2)
      (![fZ p x,fH p x] : Fin 2 → ℝ) := by
  funext s
  rw [← coefficient_source]
  rcases s with ⟨i,k⟩ | k
  · fin_cases k <;> simp [coefficient,activity,fA,fB,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ] <;> ring
  · fin_cases k <;> simp [coefficient,activity,fZ,fH,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_sub_distrib] <;>
      simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,mul_comm x.z] <;> ring

end SharedResourceRealizations
