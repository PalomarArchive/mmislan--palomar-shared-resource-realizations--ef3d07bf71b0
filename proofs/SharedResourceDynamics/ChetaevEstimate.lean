module
public import proofs.SharedResourceDynamics.BilinearEnergy
public import proofs.SharedResourceDynamics.NonlinearEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace SharedResourceDynamics
open Set

noncomputable def symmetricFormEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (x : V) : ℝ := (1/2:ℝ)*B x x

theorem symmetric_form_energy_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ) (x : V) :
    symmetricFormEnergy B (r • x)=r^2*symmetricFormEnergy B x := by
  simp only [symmetricFormEnergy,map_smul,smul_apply,smul_eq_mul]
  ring

theorem continuous_symmetric_form_energy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) : Continuous (symmetricFormEnergy B) :=
  (B.continuous.clm_apply continuous_id).const_mul (1/2:ℝ)

theorem symmetric_form_energy_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ x y,B x y=B y x)
    {s : Set ℝ} {t : ℝ} {x : ℝ → V} {v : V} (hx : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun r => symmetricFormEnergy B (x r)) (B (x t) v) s t := by
  have hform := B.hasFDerivAt.comp_hasDerivWithinAt t hx
  have h := (hform.clm_apply hx).const_mul (1/2:ℝ)
  have heq : (1/2:ℝ)*(B v (x t)+B (x t) v)=B (x t) v := by
    rw [hsym v (x t)]
    ring
  have hh : HasDerivWithinAt (fun r => symmetricFormEnergy B (x r))
      ((1/2:ℝ)*(B v (x t)+B (x t) v)) s t := h
  rw [heq] at hh
  exact hh

theorem bilinear_norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (x y : V) : |B x y| ≤ ‖B‖*‖x‖*‖y‖ := by
  calc
    _ = ‖B x y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖B x‖*‖y‖ := (B x).le_opNorm y
    _ ≤ (‖B‖*‖x‖)*‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)

theorem symmetric_form_energy_upper {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (x : V) :
    symmetricFormEnergy B x ≤ (‖B‖+1)*‖x‖^2 := by
  have ha := le_abs_self (B x x)
  have hb := bilinear_norm_bound B x x
  have hnn := mul_nonneg (norm_nonneg B) (sq_nonneg ‖x‖)
  unfold symmetricFormEnergy
  nlinarith [sq_nonneg ‖x‖]

/-- A symmetric form with strictly positive derivative along J supplies a
fixed nonlinear exit radius whenever its initial energy is positive.
The form itself may be indefinite. This is the Chetaev step, not a claim
that an unstable characteristic root alone proves nonlinear instability. -/
theorem chetaev_nonlinear_exit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (J : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ x y,B x y=B y x) (hpositive : ∀ x,x ≠ 0 → 0 < B x (J x))
    (R : V → V) (K : ℝ) (hK : 0 ≤ K) (hR : ∀ x,‖R x‖ ≤ K*‖x‖^2) :
    ∃ rho : ℝ,0 < rho ∧ ∀ x : ℝ → V,ContinuousOn x (Ici 0) →
      (∀ t,0 ≤ t → HasDerivWithinAt x (J (x t)+R (x t)) (Ici 0) t) →
      0 < symmetricFormEnergy B (x 0) → ∃ t : ℝ,0 ≤ t ∧ rho ≤ ‖x t‖ := by
  have hDc : Continuous (fun x => B x (J x)) := B.continuous.clm_apply J.continuous
  have hDscale (r : ℝ) (x : V) : B (r • x) (J (r • x))=r^2*B x (J x) := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  obtain ⟨q,M',hq,hM',hlinear⟩ := positive_quadratic_bounds (fun x => B x (J x))
    hDc hDscale hpositive
  let L := ‖B‖
  have hL : 0 ≤ L := norm_nonneg B
  let M := L+1
  have hM : 0 < M := by dsimp [M]; linarith
  obtain ⟨rho,hrho,hradius⟩ := exists_quadratic_decay_radius L K q hL hK hq
  let beta := q/(2*M)
  have hbeta : 0 < beta := div_pos hq (by positivity)
  refine ⟨rho,hrho,?_⟩
  intro x hc hd hinit
  by_contra! hstay
  let E := fun t => symmetricFormEnergy B (x t)
  let E' := fun t => B (x t) (J (x t)+R (x t))
  have hEc : ContinuousOn E (Ici 0) := (continuous_symmetric_form_energy B).comp_continuousOn hc
  have hEd : ∀ t,0 ≤ t → HasDerivWithinAt E (E' t) (Ici 0) t :=
    fun t ht => symmetric_form_energy_derivative B hsym (hd t ht)
  have hpert (t : ℝ) : -(L*K*‖x t‖^3) ≤ B (x t) (R (x t)) := by
    have hb := bilinear_norm_bound B (x t) (R (x t))
    have hm := mul_le_mul_of_nonneg_left (hR (x t)) (mul_nonneg hL (norm_nonneg (x t)))
    have hbound : |B (x t) (R (x t))| ≤ L*K*‖x t‖^3 := by
      calc
        _ ≤ L*‖x t‖*‖R (x t)‖ := hb
        _ ≤ L*‖x t‖*(K*‖x t‖^2) := hm
        _ = _ := by ring
    exact (abs_le.mp hbound).1
  have hgrowth : ∀ t,0 ≤ t → beta*E t ≤ E' t := by
    intro t ht
    have hsmall : L*K*‖x t‖ ≤ q/2 :=
      (mul_le_mul_of_nonneg_left (hstay t ht).le (mul_nonneg hL hK)).trans hradius
    have hquad := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x t‖)
    have hD : (q/2)*‖x t‖^2 ≤ E' t := by
      dsimp [E']
      rw [map_add]
      have hj := (hlinear (x t)).1
      have hp := hpert t
      nlinarith
    have hE := symmetric_form_energy_upper B (x t)
    have hmul := mul_le_mul_of_nonneg_left hE hbeta.le
    have hcancel : beta*M=q/2 := by dsimp [beta]; field_simp [hM.ne']
    rw [← mul_assoc,hcancel] at hmul
    exact hmul.trans hD
  have hnormsq (t : ℝ) (ht : 0 ≤ t) : ‖x t‖^2 ≤ rho^2 := by
    nlinarith [norm_nonneg (x t),hstay t ht]
  have hEbound (t : ℝ) (ht : 0 ≤ t) : E t ≤ M*rho^2 :=
    (symmetric_form_energy_upper B (x t)).trans
      (mul_le_mul_of_nonneg_left (hnormsq t ht) hM.le)
  let A := M*rho^2+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hratio : 1 < A/E 0 := (lt_div_iff₀ hinit).mpr (by linarith [hEbound 0 le_rfl])
  let t := Real.log (A/E 0)/beta
  have ht : 0 ≤ t := (div_pos (Real.log_pos hratio) hbeta).le
  have hexp : Real.exp (beta*t)=A/E 0 := by
    have harg : beta*t=Real.log (A/E 0) := by
      dsimp [t]
      field_simp [hbeta.ne']
    rw [harg,Real.exp_log (div_pos hA hinit)]
  have hcancel : E 0*(A/E 0)=A := by
    field_simp [show E 0 ≠ 0 from hinit.ne']
  have hbound := scalar_exponential_lower E E' beta hEc hEd hgrowth t ht
  rw [hexp,hcancel] at hbound
  have hu := hEbound t ht
  dsimp [A] at hbound
  linarith

end SharedResourceDynamics
