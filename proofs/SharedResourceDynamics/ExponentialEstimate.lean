module
public import proofs.SharedResourceDynamics.BilinearEnergy
public import proofs.SharedResourceDynamics.NonlinearEnergy

@[expose] public section

namespace SharedResourceDynamics
open Set

/-- A strict bounded quadratic form and a quadratic Taylor remainder yield
uniform local exponential decay for the actual global trajectory. Constants
are selected before the initial state and trajectory. Global existence is
supplied independently by the model's permanence theorem. -/
theorem nonlinear_exponential_estimate {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (J : V →L[ℝ] V) (H : StrictBilinearEnergy V J) (R : V → V) (K : ℝ)
    (hK : 0 ≤ K) (hR : ∀ x,‖R x‖ ≤ K*‖x‖^2) :
    ∃ delta C alpha : ℝ,0 < delta ∧ 0 < C ∧ 0 < alpha ∧
      ∀ x : ℝ → V,ContinuousOn x (Ici 0) →
        (∀ t,0 ≤ t → HasDerivWithinAt x (J (x t)+R (x t)) (Ici 0) t) →
        ‖x 0‖ < delta → ∀ t,0 ≤ t →
          ‖x t‖ ≤ C*Real.exp (-alpha*t)*‖x 0‖ := by
  obtain ⟨m,M,q,hm,hM,hq,hbounds⟩ := H.norm_bounds
  let L := ‖H.form‖
  have hL : 0 ≤ L := norm_nonneg H.form
  obtain ⟨rho,hrho,hradius⟩ := exists_quadratic_decay_radius L K q hL hK hq
  let beta := q/(2*M)
  have hbeta : 0 < beta := div_pos hq (by positivity)
  let r := m*rho^2/(M+1)
  have hr : 0 < r := div_pos (mul_pos hm (sq_pos_of_pos hrho)) (by linarith)
  let delta := min 1 r/2
  have hdelta : 0 < delta := div_pos (lt_min zero_lt_one hr) (by norm_num)
  have hdelta1 : delta ≤ 1/2 := by
    have h := min_le_left (1:ℝ) r
    dsimp [delta]
    linarith
  have hdeltar : delta < r := by
    have h := min_le_right (1:ℝ) r
    dsimp [delta]
    linarith
  let C := Real.sqrt (M/m)
  have hC : 0 < C := Real.sqrt_pos.mpr (div_pos hM hm)
  refine ⟨delta,C,beta/2,hdelta,hC,by positivity,?_⟩
  intro x hc hd hinit
  let E' : ℝ → ℝ := fun t => H.form (x t) (J (x t)+R (x t))
  have hEd : ∀ t,0 ≤ t →
      HasDerivWithinAt (fun s => H.energy (x s)) (E' t) (Ici 0) t :=
    fun t ht => H.hasDerivWithinAt_energy (hd t ht)
  have hpert (t : ℝ) : H.form (x t) (R (x t)) ≤ L*K*‖x t‖^3 := by
    have ha := le_abs_self (H.form (x t) (R (x t)))
    have hb := H.remainder_bound (x t) (R (x t))
    have hmR := mul_le_mul_of_nonneg_left (hR (x t))
      (mul_nonneg hL (norm_nonneg (x t)))
    calc
      _ ≤ |H.form (x t) (R (x t))| := ha
      _ ≤ L*‖x t‖*‖R (x t)‖ := hb
      _ ≤ L*‖x t‖*(K*‖x t‖^2) := hmR
      _ = L*K*‖x t‖^3 := by ring
  have hlinear (t : ℝ) : E' t ≤ -q*‖x t‖^2+L*K*‖x t‖^3 := by
    dsimp [E']
    rw [map_add]
    exact add_le_add (hbounds (x t)).2.2 (hpert t)
  have hdecay : ∀ t,0 ≤ t → ‖x t‖ ≤ rho → E' t ≤ -beta*H.energy (x t) := by
    intro t ht htrho
    exact quadratic_remainder_energy_decay ‖x t‖ (H.energy (x t)) (E' t) L K q M rho
      hL hK hq hM htrho hradius (hbounds (x t)).2.1 (hlinear t)
  have hstronginit : M*‖x 0‖^2 < m*rho^2 := by
    have hn0 : 0 ≤ ‖x 0‖ := norm_nonneg _
    have hn1 : ‖x 0‖ ≤ 1 := by linarith
    have hsq : ‖x 0‖^2 ≤ ‖x 0‖ := by nlinarith
    have hnr : ‖x 0‖^2 < m*rho^2/(M+1) := (hsq.trans_lt hinit).trans hdeltar
    have hmul := (lt_div_iff₀ (by linarith : 0 < M+1)).mp hnr
    nlinarith [sq_nonneg ‖x 0‖]
  obtain ⟨hstay,henergy⟩ := nonlinear_energy_trap_decay x H.energy E' m M rho beta
    hm hrho hbeta (H.continuous_energy.comp_continuousOn hc) hEd
    (fun y => ⟨(hbounds y).1,(hbounds y).2.1⟩) hdecay hstronginit
  intro t ht
  have hEt := henergy t ht
  have hexp : (Real.exp (-(beta/2)*t))^2=Real.exp (-beta*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hCsq : C^2=M/m := Real.sq_sqrt (div_pos hM hm).le
  have hrightsq : m*(C*Real.exp (-(beta/2)*t)*‖x 0‖)^2=
      M*Real.exp (-beta*t)*‖x 0‖^2 := by
    rw [mul_pow,mul_pow,hCsq,hexp]
    field_simp [hm.ne']
  have hE0 := mul_le_mul_of_nonneg_right (hbounds (x 0)).2.1 (Real.exp_pos (-beta*t)).le
  have hnormsq : m*‖x t‖^2 ≤ m*(C*Real.exp (-(beta/2)*t)*‖x 0‖)^2 := by
    rw [hrightsq]
    calc
      m*‖x t‖^2 ≤ H.energy (x t) := (hbounds (x t)).1
      _ ≤ H.energy (x 0)*Real.exp (-beta*t) := hEt
      _ ≤ M*‖x 0‖^2*Real.exp (-beta*t) := hE0
      _ = _ := by ring
  have hsquares := le_of_mul_le_mul_left hnormsq hm
  have hright : 0 ≤ C*Real.exp (-(beta/2)*t)*‖x 0‖ := by positivity
  nlinarith [norm_nonneg (x t)]

end SharedResourceDynamics
