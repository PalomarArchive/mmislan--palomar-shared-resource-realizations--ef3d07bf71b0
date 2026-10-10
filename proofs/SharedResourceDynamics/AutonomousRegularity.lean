module
public import proofs.EndotacticPermanence.CaratheodoryInterface
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace SharedResourceDynamics
open EndotacticPermanence Set Filter MeasureTheory
open scoped Topology

/-- For an autonomous continuous field, the AC/a.e. trajectory supplied by
permanence is a classical forward trajectory. The derivative at zero is
one-sided; no value of the trajectory before zero is constrained. -/
theorem autonomous_ac_classical {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (hF : Continuous F) (x0 : Fin d → ℝ) (x : ℝ → (Fin d → ℝ))
    (hx : IsCaratheodorySolution (fun _ => F) x0 x) :
    ContinuousOn x (Ici 0) ∧
      ∀ t,0 ≤ t → HasDerivWithinAt x (F (x t)) (Ici 0) t := by
  have hcurve := forward_curve_iff_ac_ode.mpr hx
  have hnear (t : ℝ) : Icc 0 (t+1) ∈ 𝓝[Ici 0] t := by
    apply Filter.inter_mem self_mem_nhdsWithin
    exact nhdsWithin_le_nhds (Iic_mem_nhds (by linarith : t < t+1))
  have hc : ContinuousOn x (Ici 0) := by
    intro t ht
    have hT : 0 ≤ t+1 := by linarith [show 0 ≤ t from ht]
    have hlocal := (hx.2.1 (t+1) hT).continuousOn
    rw [uIcc_of_le hT] at hlocal
    exact (hlocal t ⟨ht,by linarith⟩).mono_of_mem_nhdsWithin (hnear t)
  have hFc : ContinuousOn (fun t => F (x t)) (Ici 0) := hF.comp_continuousOn hc
  refine ⟨hc,?_⟩
  intro t ht
  have hT : 0 ≤ t+1 := by linarith
  have hint := hcurve.2.1 (t+1) hT
  have htmem : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
  have hsmall : uIcc 0 t ⊆ uIcc 0 (t+1) := by
    rw [uIcc_of_le ht,uIcc_of_le hT]
    exact Icc_subset_Icc_right (by linarith)
  have hit := hint.1.mono_set hsmall
  have hd : HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u,F (x s))
      (F (x t)) (Ici 0) t := by
    by_cases ht0 : t=0
    · subst t
      exact intervalIntegral.integral_hasDerivWithinAt_right
        (s:=Ici 0) (t:=Ioi 0) hit
        ((hFc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0)
        ((hFc 0 le_rfl).mono Ioi_subset_Ici_self)
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hmeas := (hFc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter
        (μ := volume) isOpen_Ioi t htp
      exact (intervalIntegral.integral_hasDerivAt_right hit hmeas
        (hFc.continuousAt (Ici_mem_nhds htp))).hasDerivWithinAt
  have heq : x =ᶠ[𝓝[Ici 0] t] (fun u => x0+∫ s in (0:ℝ)..u,F (x s)) := by
    filter_upwards [hnear t] with u hu
    exact hint.2 u hu
  exact (hd.const_add x0).congr_of_eventuallyEq heq (hint.2 t htmem)

/-- Conversely, a classical forward trajectory of a continuous autonomous
field is locally AC and solves the a.e. ODE. This is needed to transfer the
supplier's ambient uniqueness to the manuscript's classical semantics. -/
theorem autonomous_classical_ac {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (hF : Continuous F) (x0 : Fin d → ℝ) (x : ℝ → (Fin d → ℝ)) (hx0 : x 0=x0)
    (hc : ContinuousOn x (Ici 0))
    (hd : ∀ t,0 ≤ t → HasDerivWithinAt x (F (x t)) (Ici 0) t) :
    IsCaratheodorySolution (fun _ => F) x0 x := by
  have hC1 : ContDiffOn ℝ 1 x (Ici 0) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt,?_⟩
    exact (hF.comp_continuousOn hc).congr
      (fun t ht => (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))
  refine ⟨hx0,?_,?_⟩
  · intro T hT
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply hC1.mono
    rw [uIcc_of_le hT]
    exact Icc_subset_Ici_self
  · intro T hT
    exact Filter.Eventually.of_forall (fun t ht =>
      (hd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))

end SharedResourceDynamics
