module
public import Mathlib

@[expose] public section

namespace SharedResourceDynamics
open Set Filter
open scoped Topology

/-- A strict Lyapunov function and an eventual compact trap imply actual
trajectory convergence. Compactness supplies a uniform negative derivative
away from each positive energy sublevel; no LaSalle or spectral assumption
is supplied by a caller. -/
theorem compact_strict_lyapunov_convergence {V : Type*} [NormedAddCommGroup V]
    (X : ℝ → V) (xref : V) (E D : V → ℝ) (K : Set V) (T0 : ℝ)
    (hT0 : 0 ≤ T0) (hK : IsCompact K) (htrap : ∀ t,T0 ≤ t → X t ∈ K)
    (hEc : ContinuousOn E K) (hDc : ContinuousOn D K) (hEzero : E xref=0)
    (hEpos : ∀ x ∈ K,x ≠ xref → 0 < E x)
    (hDneg : ∀ x ∈ K,x ≠ xref → D x < 0)
    (hUcont : ContinuousOn (fun t => E (X t)) (Ici 0))
    (hUder : ∀ t,0 ≤ t → HasDerivWithinAt (fun s => E (X s)) (D (X t)) (Ici 0) t)
    (hUnonneg : ∀ t,0 ≤ t → 0 ≤ E (X t))
    (hDnonpos : ∀ t,0 ≤ t → D (X t) ≤ 0) :
    Tendsto X atTop (𝓝 xref) := by
  have hanti : AntitoneOn (fun t => E (X t)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ)) hUcont
      (fun t ht => (hUder t (interior_subset ht)).mono interior_subset)
      (fun t ht => hDnonpos t (interior_subset ht))
  have henergy : ∀ eps : ℝ,0 < eps → ∃ T : ℝ,T0 ≤ T ∧ ∀ t,T ≤ t → E (X t) < eps := by
    intro eps heps
    have hentry : ∃ t : ℝ,T0 ≤ t ∧ E (X t) < eps := by
      by_contra! hn
      let K' := K ∩ E ⁻¹' Ici eps
      have hK' : IsCompact K' := hEc.upperSemicontinuousOn.isCompact_inter_preimage_Ici hK eps
      have hne : K'.Nonempty := ⟨X T0,htrap T0 le_rfl,hn T0 le_rfl⟩
      obtain ⟨xm,hxm,hmax⟩ := hK'.exists_isMaxOn hne (hDc.mono inter_subset_left)
      have hxmne : xm ≠ xref := by
        intro heq
        have hm := hxm.2
        change eps ≤ E xm at hm
        rw [heq,hEzero] at hm
        linarith
      let c := -D xm
      have hc : 0 < c := neg_pos.mpr (hDneg xm hxm.1 hxmne)
      have hDupper : ∀ t,T0 ≤ t → D (X t) ≤ -c := by
        intro t ht
        have hh : D (X t) ≤ D xm :=
          hmax (show X t ∈ K' from ⟨htrap t ht,hn t ht⟩)
        simpa only [c,neg_neg] using hh
      let F : ℝ → ℝ := fun t => E (X t)+c*(t-T0)
      have hsubset : Ici T0 ⊆ Ici (0:ℝ) := fun t ht => hT0.trans ht
      have hFc : ContinuousOn F (Ici T0) :=
        (hUcont.mono hsubset).add ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
      have hFd : ∀ t ∈ interior (Ici T0),
          HasDerivWithinAt F (D (X t)+c) (interior (Ici T0)) t := by
        intro t ht
        have hUt := (hUder t (hsubset (interior_subset ht))).mono (interior_subset.trans hsubset)
        convert hUt.add ((((hasDerivAt_id t).sub_const T0).const_mul c).hasDerivWithinAt) using 1
        · funext u
          simp [F,Pi.add_apply]
        · simp only [mul_one]
      have hFnonpos : ∀ t ∈ interior (Ici T0),D (X t)+c ≤ 0 := by
        intro t ht
        linarith [hDupper t (interior_subset ht)]
      have hFanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T0) hFc hFd hFnonpos
      let t := T0+(E (X T0)+1)/c
      have htt : T0 ≤ t := by
        dsimp [t]
        have hp : 0 ≤ (E (X T0)+1)/c := div_nonneg (by linarith [hUnonneg T0 hT0]) hc.le
        linarith
      have hbound := hFanti (show T0 ∈ Ici T0 from le_rfl) (show t ∈ Ici T0 from htt) htt
      have hcancel : c*((E (X T0)+1)/c)=E (X T0)+1 := by
        field_simp [hc.ne']
      dsimp [F,t] at hbound
      have htpos : 0 ≤ T0+(E (X T0)+1)/c := hT0.trans htt
      have hu := hUnonneg _ htpos
      nlinarith
    obtain ⟨T,hT,hsmall⟩ := hentry
    refine ⟨T,hT,?_⟩
    intro t ht
    exact (hanti (hT0.trans hT) (hT0.trans (hT.trans ht)) ht).trans_lt hsmall
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  let A := K ∩ {x | eps ≤ ‖x-xref‖}
  have hA : IsCompact A := hK.inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))
  by_cases hne : A.Nonempty
  · obtain ⟨xm,hxm,hmin⟩ := hA.exists_isMinOn hne (hEc.mono inter_subset_left)
    have hxmne : xm ≠ xref := by
      intro h
      have hm := hxm.2
      change eps ≤ ‖xm-xref‖ at hm
      simp only [h,sub_self,norm_zero] at hm
      linarith
    have hpositive := hEpos xm hxm.1 hxmne
    obtain ⟨T,hT,hsmall⟩ := henergy (E xm) hpositive
    refine ⟨T,?_⟩
    intro t ht
    rw [dist_eq_norm]
    by_contra! hn
    have hmem : X t ∈ A := ⟨htrap t (hT.trans ht),hn⟩
    have hle : E xm ≤ E (X t) := hmin hmem
    linarith [hsmall t ht]
  · refine ⟨T0,?_⟩
    intro t ht
    rw [dist_eq_norm]
    by_contra! hn
    exact hne ⟨X t,htrap t ht,hn⟩

end SharedResourceDynamics
