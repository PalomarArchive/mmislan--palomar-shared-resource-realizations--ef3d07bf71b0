module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SharedResourceDynamics
open Set

/-- Integrating-factor estimate on forward time, including continuity and
one-sided derivatives at zero. The exponent may have either sign. -/
theorem scalar_exponential_upper (E E' : ℝ → ℝ) (beta : ℝ)
    (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt E (E' t) (Ici 0) t)
    (hi : ∀ t, 0 ≤ t → E' t ≤ -beta*E t)
    (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0*Real.exp (-beta*t) := by
  let F : ℝ → ℝ := fun s => Real.exp (beta*s)*E s
  have hFcont : ContinuousOn F (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hc
  have hFder : ∀ s ∈ interior (Ici (0:ℝ)),
      HasDerivWithinAt F (Real.exp (beta*s)*(E' s+beta*E s))
        (interior (Ici 0)) s := by
    intro s hs
    have hEs := (hd s (interior_subset hs)).mono interior_subset
    have hexp : HasDerivWithinAt (fun u : ℝ => Real.exp (beta*u))
        (Real.exp (beta*s)*beta) (interior (Ici 0)) s := by
      simpa using ((hasDerivAt_id s).const_mul beta).exp.hasDerivWithinAt
    have hraw : HasDerivWithinAt F
        (Real.exp (beta*s)*beta*E s+Real.exp (beta*s)*E' s)
        (interior (Ici 0)) s := hexp.mul hEs
    have heq : Real.exp (beta*s)*beta*E s+Real.exp (beta*s)*E' s=
        Real.exp (beta*s)*(E' s+beta*E s) := by ring
    rwa [heq] at hraw
  have hFnonpos : ∀ s ∈ interior (Ici (0:ℝ)),
      Real.exp (beta*s)*(E' s+beta*E s) ≤ 0 := by
    intro s hs
    have hEs := hi s (interior_subset hs)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    hFcont hFder hFnonpos
  have hbound : Real.exp (beta*t)*E t ≤ E 0 := by
    simpa [F] using hanti (by simp : (0:ℝ) ∈ Ici 0)
      (show t ∈ Ici 0 from ht) ht
  calc
    E t=Real.exp (-beta*t)*(Real.exp (beta*t)*E t) := by
      rw [← mul_assoc,← Real.exp_add]
      simp
    _ ≤ Real.exp (-beta*t)*E 0 :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = E 0*Real.exp (-beta*t) := mul_comm _ _

/-- The lower estimate used by the nonlinear exit argument. -/
theorem scalar_exponential_lower (E E' : ℝ → ℝ) (beta : ℝ)
    (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt E (E' t) (Ici 0) t)
    (hi : ∀ t, 0 ≤ t → beta*E t ≤ E' t)
    (t : ℝ) (ht : 0 ≤ t) : E 0*Real.exp (beta*t) ≤ E t := by
  have hb := scalar_exponential_upper (fun s => -E s) (fun s => -E' s)
    (-beta) hc.neg (fun s hs => (hd s hs).neg)
    (fun s hs => by have hh := hi s hs; nlinarith) t ht
  simp only [neg_neg,neg_mul] at hb
  linarith

end SharedResourceDynamics
