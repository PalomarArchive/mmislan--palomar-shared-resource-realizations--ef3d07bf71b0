module
public import proofs.SharedResourceRealizations.ScalarAlgebra

@[expose] public section

namespace SharedResourceRealizations

noncomputable def scalarState {I : Type*} (p : Rates I) (z : ℝ) : State I :=
  ⟨(fun i => reducedA p i z),(fun i => reducedB p i z),z,(p.u*z+p.v*z^2)/(2+p.d)⟩

theorem scalarState_positive {I : Type*} (p : Rates I) (hp : p.Positive) (z : ℝ)
    (hz : 0 < z) : (scalarState p z).Positive := by
  refine ⟨fun i => ⟨reducedA_pos p hp i z hz.le,reducedB_pos p hp i z hz.le⟩,hz,?_⟩
  apply div_pos
  · exact add_pos (mul_pos hp.2.1 hz) (mul_pos hp.2.2.1 (sq_pos_of_pos hz))
  · linarith [hp.2.2.2]

theorem private_scalar_stationary {I : Type*} (p : Rates I) (hp : p.Positive) (z : ℝ)
    (hz : 0 ≤ z) (i : I) :
    fA p (scalarState p z) i=0 ∧ fB p (scalarState p z) i=0 := by
  have hA := reducedA_equation p hp i z hz
  have hB := reducedB_identity p i z hz
  dsimp [privateT] at hA
  dsimp [fA,fB,scalarState]
  constructor
  · linear_combination -2*hA+hB
  · linear_combination hA-hB

theorem shared_scalar_stationary {I : Type*} [Fintype I] (p : Rates I) (hp : p.Positive)
    (z : ℝ) : fH p (scalarState p z)=0 ∧ fZ p (scalarState p z)= -residual p z := by
  have hd : 2+p.d ≠ 0 := by linarith [hp.2.2.2]
  constructor
  · dsimp [fH,scalarState]
    field_simp [hd]
    ring
  · dsimp [fZ,scalarState,residual,sharedG,reducedK]
    simp only [Finset.sum_sub_distrib]
    field_simp [hd]
    simp_rw [mul_comm z]
    ring

theorem scalar_stationary_iff {I : Type*} [Fintype I] (p : Rates I) (hp : p.Positive)
    (z : ℝ) (hz : 0 ≤ z) : Stationary p (scalarState p z) ↔ residual p z=0 := by
  have hshared := shared_scalar_stationary p hp z
  constructor
  · intro hs
    linarith [hs.2.1,hshared.2]
  · intro hr
    exact ⟨private_scalar_stationary p hp z hz,by linarith [hshared.2],hshared.1⟩

theorem stationary_reconstruction {I : Type*} [Fintype I] (p : Rates I) (hp : p.Positive)
    (x : State I) (hx : x.Positive) (hs : Stationary p x) : x=scalarState p x.z := by
  have hzden : x.z+2 ≠ 0 := by linarith [hx.2.1]
  have hB : x.B=fun i => reducedB p i x.z := by
    funext i
    have ha := (hs.1 i).1
    have hb := (hs.1 i).2
    dsimp [fA] at ha
    dsimp [fB] at hb
    apply (eq_div_iff hzden).mpr
    linear_combination -ha-2*hb
  have hA : x.A=fun i => reducedA p i x.z := by
    funext i
    apply positiveRoot_unique (p.e i) (privateT p i x.z) (x.A i)
      (hp.1 i).2.2.le (privateT_pos p hp i x.z hx.2.1.le) (hx.1 i).1.le
    have ha := (hs.1 i).1
    have hb := (hs.1 i).2
    dsimp [fA] at ha
    dsimp [fB] at hb
    dsimp [privateT]
    have hi : x.B i=reducedB p i x.z := congrFun hB i
    rw [← hi]
    linear_combination -ha-hb
  have hH : x.H=(p.u*x.z+p.v*x.z^2)/(2+p.d) := by
    apply (eq_div_iff (show 2+p.d ≠ 0 by linarith [hp.2.2.2])).mpr
    have hh := hs.2.2
    dsimp [fH] at hh
    linear_combination -hh
  cases x
  simp only [State.mk.injEq,scalarState]
  exact ⟨hA,hB,True.intro,hH⟩

end SharedResourceRealizations
