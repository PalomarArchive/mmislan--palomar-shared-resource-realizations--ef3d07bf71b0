module
public import proofs.SharedResourceRealizations.ScalarAlgebra

@[expose] public section

namespace SharedResourceRealizations

noncomputable def resourceCut {I : Type*} (p : Rates I) : ℝ :=
  max 0 (p.u*(1-p.d)/(p.v*(1+2*p.d)))

theorem resourceCut_nonneg {I : Type*} (p : Rates I) : 0 ≤ resourceCut p := le_max_left _ _

theorem sharedG_factor {I : Type*} (p : Rates I) (z : ℝ) :
    sharedG p z=z*(p.v*(1+2*p.d)*z-p.u*(1-p.d))/(2+p.d) := by
  unfold sharedG
  ring

theorem resourceCut_iff {I : Type*} (p : Rates I) (hp : p.Positive) (z : ℝ) (hz : 0 < z) :
    0 ≤ sharedG p z ↔ resourceCut p ≤ z := by
  have hq : 0 < p.v*(1+2*p.d) := mul_pos hp.2.2.1 (by linarith [hp.2.2.2])
  have hd : 0 < 2+p.d := by linarith [hp.2.2.2]
  rw [sharedG_factor,le_div_iff₀ hd,zero_mul,mul_nonneg_iff_of_pos_left hz]
  rw [resourceCut,max_le_iff]
  have hh : p.u*(1-p.d)/(p.v*(1+2*p.d)) ≤ z ↔
      p.u*(1-p.d) ≤ z*(p.v*(1+2*p.d)) := div_le_iff₀ hq
  rw [hh]
  constructor
  · intro h
    exact ⟨hz.le,by nlinarith⟩
  · rintro ⟨_,h⟩
    nlinarith

theorem sharedG_monotone {I : Type*} (p : Rates I) (hp : p.Positive) (z₁ z₂ : ℝ)
    (hz₁ : resourceCut p ≤ z₁) (hzz : z₁ ≤ z₂) : sharedG p z₁ ≤ sharedG p z₂ := by
  have hq : 0 < p.v*(1+2*p.d) := mul_pos hp.2.2.1 (by linarith [hp.2.2.2])
  have hden : 0 < 2+p.d := by linarith [hp.2.2.2]
  have hz0 : 0 ≤ z₁ := le_trans (resourceCut_nonneg p) hz₁
  have hcut : p.u*(1-p.d) ≤ z₁*(p.v*(1+2*p.d)) :=
    (div_le_iff₀ hq).mp (le_trans (le_max_right _ _) hz₁)
  have hfac : 0 ≤ p.v*(1+2*p.d)*(z₁+z₂)-p.u*(1-p.d) := by
    nlinarith [mul_nonneg hq.le (show 0 ≤ z₂ by linarith)]
  have hid : sharedG p z₂-sharedG p z₁ =
      (z₂-z₁)*(p.v*(1+2*p.d)*(z₁+z₂)-p.u*(1-p.d))/(2+p.d) := by
    unfold sharedG
    ring
  have hn := div_nonneg (mul_nonneg (sub_nonneg.mpr hzz) hfac) hden.le
  rw [← hid] at hn
  linarith

theorem residual_strict {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (z₁ z₂ : ℝ) (hz₁ : resourceCut p ≤ z₁) (hzz : z₁ < z₂) : residual p z₁ < residual p z₂ := by
  have hG := sharedG_monotone p hp z₁ z₂ hz₁ hzz.le
  have hsum : (∑ i, reducedK p i z₂) < ∑ i, reducedK p i z₁ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => private_current_strict p hp i z₁ z₂
        (le_trans (resourceCut_nonneg p) hz₁) hzz)
  unfold residual
  linarith

theorem residual_monotone {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (z₁ z₂ : ℝ) (hz₁ : resourceCut p ≤ z₁) (hzz : z₁ ≤ z₂) : residual p z₁ ≤ residual p z₂ := by
  rcases hzz.eq_or_lt with h | h
  · rw [h]
  · exact (residual_strict p hp z₁ z₂ hz₁ h).le

theorem residual_zero_negative {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) : residual p 0 < 0 := by
  have hsum : 0 < ∑ i, reducedA p i 0 :=
    Finset.sum_pos (fun i _ => reducedA_pos p hp i 0 le_rfl) Finset.univ_nonempty
  simpa [residual,sharedG,reducedK] using neg_neg_of_pos hsum

theorem positiveRoot_continuous (e : ℝ) : Continuous (positiveRoot e) := by
  unfold positiveRoot
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro T
    linarith [Real.sqrt_nonneg (1+4*e*T)]

theorem reducedB_continuousOn {I : Type*} (p : Rates I) (i : I) :
    ContinuousOn (reducedB p i) (Set.Ici 0) := by
  unfold reducedB
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    have hz0 : 0 ≤ z := hz
    linarith

theorem reducedA_continuousOn {I : Type*} (p : Rates I) (i : I) :
    ContinuousOn (reducedA p i) (Set.Ici 0) := by
  apply (positiveRoot_continuous (p.e i)).comp_continuousOn
  exact continuousOn_const.add (continuousOn_const.mul (reducedB_continuousOn p i))

theorem residual_continuousOn {I : Type*} [Fintype I] (p : Rates I) :
    ContinuousOn (residual p) (Set.Ici 0) := by
  apply ContinuousOn.sub
  · unfold sharedG
    fun_prop
  · apply continuousOn_finsetSum
    intro i _
    exact (reducedA_continuousOn p i).sub (continuousOn_id.mul (reducedB_continuousOn p i))

end SharedResourceRealizations
