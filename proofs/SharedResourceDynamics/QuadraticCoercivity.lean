module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SharedResourceDynamics
open Set Metric

/-- Continuous positive degree-two energies in finite dimension have
uniform lower and upper quadratic norm bounds. The constants come from
the compact unit sphere, and are conclusions rather than assumptions. -/
theorem positive_quadratic_bounds {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (E : V → ℝ) (hc : Continuous E)
    (hscale : ∀ r : ℝ,∀ x,E (r • x)=r^2*E x)
    (hpos : ∀ x,x ≠ 0 → 0 < E x) :
    ∃ m M : ℝ,0 < m ∧ 0 < M ∧ ∀ x,m*‖x‖^2 ≤ E x ∧ E x ≤ M*‖x‖^2 := by
  have hne : (sphere (0:V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨xmin,hxmin,hmin⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn hne hc.continuousOn
  obtain ⟨xmax,hxmax,hmax⟩ := (isCompact_sphere (0:V) 1).exists_isMaxOn hne hc.continuousOn
  have hminne : xmin ≠ 0 := by
    intro h
    simp [h] at hxmin
  have hmaxne : xmax ≠ 0 := by
    intro h
    simp [h] at hxmax
  have hzero : E (0:V)=0 := by simpa using hscale 0 (0:V)
  refine ⟨E xmin,E xmax,hpos xmin hminne,hpos xmax hmaxne,?_⟩
  intro x
  by_cases hx : x=0
  · simp [hx,hzero]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ sphere (0:V) 1 := by
    simp [y,norm_smul,hn.ne']
  have heq : E y*‖x‖^2=E x := by
    change E (‖x‖⁻¹ • x)*‖x‖^2=E x
    rw [hscale]
    field_simp [hn.ne']
  constructor
  · have h := mul_le_mul_of_nonneg_right (hmin hy) (sq_nonneg ‖x‖)
    rwa [heq] at h
  · have h := mul_le_mul_of_nonneg_right (hmax hy) (sq_nonneg ‖x‖)
    rwa [heq] at h

/-- A continuous negative degree-two derivative supplies a uniform decay
margin in the same ambient norm. -/
theorem negative_quadratic_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (D : V → ℝ) (hc : Continuous D)
    (hscale : ∀ r : ℝ,∀ x,D (r • x)=r^2*D x)
    (hneg : ∀ x,x ≠ 0 → D x < 0) :
    ∃ q : ℝ,0 < q ∧ ∀ x,D x ≤ -q*‖x‖^2 := by
  obtain ⟨q,M,hq,hM,hbounds⟩ := positive_quadratic_bounds (fun x => -D x) hc.neg
    (fun r x => by simpa only [mul_neg] using congrArg Neg.neg (hscale r x))
    (fun x hx => neg_pos.mpr (hneg x hx))
  refine ⟨q,hq,?_⟩
  intro x
  have h := (hbounds x).1
  linarith

end SharedResourceDynamics
