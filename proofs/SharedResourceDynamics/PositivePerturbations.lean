module
public import Mathlib

@[expose] public section

namespace SharedResourceDynamics
open Filter
open scoped Topology

theorem positive_line_neighborhood {S : Type*} [Fintype S]
    (xref v : S → ℝ) (href : ∀ s,0 < xref s) :
    ∃ eta : ℝ,0 < eta ∧ ∀ theta : ℝ,|theta| < eta → ∀ s,0 < xref s+theta*v s := by
  have hnear : ∀ᶠ theta : ℝ in 𝓝 0,∀ s,0 < xref s+theta*v s := by
    apply eventually_all.mpr
    intro s
    have hc : Continuous (fun theta : ℝ => xref s+theta*v s) := by fun_prop
    exact (isOpen_lt continuous_const hc).mem_nhds (by simpa using href s)
  obtain ⟨eta,heta,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨eta,heta,?_⟩
  intro theta htheta
  apply hball
  simpa only [Metric.mem_ball,dist_eq_norm,sub_zero,Real.norm_eq_abs] using htheta

end SharedResourceDynamics
