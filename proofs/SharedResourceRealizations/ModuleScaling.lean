module
public import proofs.SharedResourceRealizations.SharingThreshold

@[expose] public section

namespace SharedResourceRealizations

def Homogeneous {I : Type*} (p : Rates I) : Prop :=
  ∀ i j, p.a i=p.a j ∧ p.b i=p.b j ∧ p.e i=p.e j

theorem homogeneous_current {I : Type*} (p : Rates I) (h : Homogeneous p)
    (i j : I) (z : ℝ) : reducedK p i z=reducedK p j z := by
  simp only [reducedK,reducedA,privateT,reducedB,(h i j).1,(h i j).2.1,(h i j).2.2]

/-- For identical private modules, the lower endpoint alone gives the exact
module-count inequality once the admissible interval is nonempty and K(L)>0. -/
theorem module_count_threshold {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (hh : Homogeneous p) (i : I)
    (hLU : lowerEndpoint p ≤ upperEndpoint p)
    (hK : 0 < reducedK p i (lowerEndpoint p)) :
    DisguisedToric p ↔ sharedG p (lowerEndpoint p)/reducedK p i (lowerEndpoint p) ≤ (Fintype.card I : ℝ) := by
  have hcut : ∀ j, upperCut p j=upperCut p i := by
    intro j
    simp only [upperCut,cutP,cutQ,cutT,(hh j i).1,(hh j i).2.1,(hh j i).2.2]
  have hU : upperEndpoint p=upperCut p i := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ i)
    · apply (le_upperEndpoint_iff p _).mpr
      intro j
      exact le_of_eq (hcut j).symm
  have hKU : ∀ j, reducedK p j (upperEndpoint p)=0 := by
    intro j
    rw [homogeneous_current p hh j i,hU,current_at_cut_zero p hp i]
  have hRU : 0 ≤ residual p (upperEndpoint p) := by
    unfold residual
    simp only [hKU,Finset.sum_const_zero,sub_zero]
    apply (resourceCut_iff p hp _ (by rw [hU]; exact upperCut_pos p hp i)).mpr
    exact le_trans (lowerEndpoint_resource p) hLU
  have hRL : residual p (lowerEndpoint p)=sharedG p (lowerEndpoint p)-
      (Fintype.card I : ℝ)*reducedK p i (lowerEndpoint p) := by
    unfold residual
    simp_rw [homogeneous_current p hh _ i]
    simp
  rw [shared_parameter_characterization p hp]
  unfold EndpointTest
  rw [hRL,div_le_iff₀ hK]
  constructor
  · rintro ⟨_,h,_⟩; linarith
  · intro h
    exact ⟨hLU,by linarith,hRU⟩

noncomputable def sharingCurrent (z : ℝ) : ℝ := reducedK (sharingRates (Fin 1) 1 1) 0 z
noncomputable def sharingResidual (n v z : ℝ) : ℝ := v*z^2-n*sharingCurrent z

theorem sharingCurrent_strict (z₁ z₂ : ℝ) (hz₁ : 0 ≤ z₁) (hzz : z₁ < z₂) :
    sharingCurrent z₂ < sharingCurrent z₁ :=
  private_current_strict _ (sharingRates_positive _ _ _ (by norm_num) (by norm_num)) 0 z₁ z₂ hz₁ hzz

theorem sharingCurrent_antitone (z₁ z₂ : ℝ) (hz₁ : 0 ≤ z₁) (hzz : z₁ ≤ z₂) :
    sharingCurrent z₂ ≤ sharingCurrent z₁ := by
  rcases hzz.eq_or_lt with h | h
  · rw [h]
  · exact (sharingCurrent_strict _ _ hz₁ h).le

/-- Real module-count comparison, requiring only the defining scalar roots. -/
theorem sharing_root_increases (n₁ n₂ v z₁ z₂ : ℝ)
    (hn₁ : 0 < n₁) (hn : n₁ < n₂) (hv : 0 < v) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hr₁ : sharingResidual n₁ v z₁=0) (hr₂ : sharingResidual n₂ v z₂=0) : z₁ < z₂ := by
  dsimp [sharingResidual] at hr₁ hr₂
  have hK : 0 < sharingCurrent z₁ := by
    have hh := mul_pos hv (sq_pos_of_pos hz₁)
    nlinarith
  by_contra h
  have hzz : z₂ ≤ z₁ := le_of_not_gt h
  have hkk := sharingCurrent_antitone z₂ z₁ hz₂.le hzz
  have hs : z₂^2 ≤ z₁^2 := by nlinarith
  have hn₂ : 0 < n₂ := by linarith
  have hprod := mul_pos (sub_pos.mpr hn) hK
  nlinarith [mul_nonneg hn₂.le (sub_nonneg.mpr hkk),mul_nonneg hv.le (sub_nonneg.mpr hs)]

theorem sharing_root_decreases_rate (n v₁ v₂ z₁ z₂ : ℝ)
    (hn : 0 < n) (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hr₁ : sharingResidual n v₁ z₁=0) (hr₂ : sharingResidual n v₂ z₂=0) : z₂ < z₁ := by
  dsimp [sharingResidual] at hr₁ hr₂
  by_contra h
  have hzz : z₁ ≤ z₂ := le_of_not_gt h
  have hkk := sharingCurrent_antitone z₁ z₂ hz₁.le hzz
  have hs : z₁^2 ≤ z₂^2 := by nlinarith
  have hprod := mul_pos (sub_pos.mpr hv) (sq_pos_of_pos hz₂)
  nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hkk),mul_nonneg hv₁.le (sub_nonneg.mpr hs)]

end SharedResourceRealizations
