module
public import proofs.SharedResourceDynamics.ScalarDecay

@[expose] public section

namespace SharedResourceDynamics
open Set

/-- A local energy decay inequality is enough to trap an already global
trajectory. At the energy boundary the derivative points strictly inward;
the scalar fencing theorem rules out a first exit. -/
theorem nonlinear_energy_trap_decay {V : Type*} [NormedAddCommGroup V]
    (h : ℝ → V) (E : V → ℝ) (E' : ℝ → ℝ) (m M rho beta : ℝ)
    (hm : 0 < m) (hrho : 0 < rho) (hbeta : 0 < beta)
    (hc : ContinuousOn (fun t => E (h t)) (Ici 0))
    (hd : ∀ t,0 ≤ t → HasDerivWithinAt (fun s => E (h s)) (E' t) (Ici 0) t)
    (hbounds : ∀ x,m*‖x‖^2 ≤ E x ∧ E x ≤ M*‖x‖^2)
    (hdecay : ∀ t,0 ≤ t → ‖h t‖ ≤ rho → E' t ≤ -beta*E (h t))
    (hinit : M*‖h 0‖^2 < m*rho^2) :
    (∀ t,0 ≤ t → ‖h t‖ ≤ rho) ∧
      ∀ t,0 ≤ t → E (h t) ≤ E (h 0)*Real.exp (-beta*t) := by
  have hlevel : 0 < m*rho^2 := mul_pos hm (sq_pos_of_pos hrho)
  have hnorm {x : V} (hx : E x ≤ m*rho^2) : ‖x‖ ≤ rho := by
    have hb := (hbounds x).1.trans hx
    have hs := le_of_mul_le_mul_left hb hm
    nlinarith [norm_nonneg x]
  have henergy : ∀ t,0 ≤ t → E (h t) ≤ m*rho^2 := by
    intro t ht
    have hder : ∀ s ∈ Ico (0:ℝ) t,
        HasDerivWithinAt (fun u => E (h u)) (E' s) (Ici s) s := by
      intro s hs
      exact (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)
    have hbarrier : ∀ s ∈ Ico (0:ℝ) t,E (h s)=m*rho^2 → E' s < 0 := by
      intro s hs heq
      have hle := hdecay s hs.1 (hnorm heq.le)
      rw [heq] at hle
      have hneg : -beta*(m*rho^2) < 0 := by nlinarith [mul_pos hbeta hlevel]
      exact hle.trans_lt hneg
    have hcompare := image_le_of_deriv_right_lt_deriv_boundary
      (hc.mono Icc_subset_Ici_self) hder
      ((hbounds (h 0)).2.trans hinit.le)
      (fun s => hasDerivAt_const s (m*rho^2)) hbarrier
    exact hcompare ⟨ht,le_rfl⟩
  have hstay : ∀ t,0 ≤ t → ‖h t‖ ≤ rho := fun t ht => hnorm (henergy t ht)
  refine ⟨hstay,?_⟩
  intro t ht
  exact scalar_exponential_upper (fun s => E (h s)) E' beta hc hd
    (fun s hs => hdecay s hs (hstay s hs)) t ht

/-- The explicit quadratic Taylor remainder produces a local energy decay
estimate. This calculation is independent of a supplied linearization theorem. -/
theorem quadratic_remainder_energy_decay (n E D L K q M rho : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hq : 0 < q) (hM : 0 < M)
    (hnrho : n ≤ rho) (hrho : L*K*rho ≤ q/2)
    (hE : E ≤ M*n^2) (hD : D ≤ -q*n^2+L*K*n^3) :
    D ≤ -(q/(2*M))*E := by
  have hsmall : L*K*n ≤ q/2 :=
    (mul_le_mul_of_nonneg_left hnrho (mul_nonneg hL hK)).trans hrho
  have hquad := mul_le_mul_of_nonneg_right hsmall (sq_nonneg n)
  have hlin : D ≤ -(q/2)*n^2 := by nlinarith
  have hbeta : 0 < q/(2*M) := div_pos hq (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hE hbeta.le
  have hcancel : (q/(2*M))*M=q/2 := by field_simp [hM.ne']
  rw [← mul_assoc,hcancel] at hmul
  linarith

theorem exists_quadratic_decay_radius (L K q : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hq : 0 < q) :
    ∃ rho : ℝ,0 < rho ∧ L*K*rho ≤ q/2 := by
  have hden : 0 < 2*L*K+1 := by positivity
  refine ⟨q/(2*L*K+1),div_pos hq hden,?_⟩
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have hfrac : q/(2*L*K+1)*(2*L*K+1)=q := div_mul_cancel₀ _ hden.ne'
  have hpos : 0 ≤ q/(2*L*K+1) := (div_pos hq hden).le
  nlinarith

end SharedResourceDynamics
