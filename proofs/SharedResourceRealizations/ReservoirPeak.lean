module
public import proofs.SharedResourceRealizations.SourceReduction

@[expose] public section

namespace SharedResourceRealizations

/-- A unique height-two vertex bounds the upward drift at any height-one vertex.
This finite circulation lemma includes self loops and needs no forced-edge claim. -/
theorem reservoir_peak {C : Type*} [Fintype C] [DecidableEq C]
    (q : C → C → ℝ) (L : C → ℝ) (B T : C)
    (hBT : B ≠ T) (hn : ∀ c t, 0 ≤ q c t)
    (hb : ∀ c, ∑ t, q c t=∑ t, q t c)
    (hB : L B=1) (hT : L T=2) (hL : ∀ c, c ≠ T → L c ≤ 1) :
    (∑ c, q B c*(L c-L B)) ≤ -(∑ c, q T c*(L c-L T)) := by
  have hlow : (∑ c, q B c*(L c-L B)) ≤ q B T := by
    calc
      _ ≤ ∑ c, if c=T then q B T else 0 := by
        apply Finset.sum_le_sum
        intro c _
        by_cases h : c=T
        · subst c; norm_num [hB,hT]
        · simp only [h,ite_false,hB]
          exact mul_nonpos_of_nonneg_of_nonpos (hn _ _) (sub_nonpos.mpr (hL c h))
      _ = _ := by simp
  have hin : q B T+q T T ≤ ∑ c, q c T := by
    calc
      _ = (∑ c, if c=B then q B T else 0)+(∑ c, if c=T then q T T else 0) := by simp
      _ = ∑ c, if c=B then q B T else if c=T then q T T else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : c=B
        · subst c; simp [hBT]
        · simp [hc]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c _
        split_ifs with h h
        · subst c; exact le_rfl
        · subst c; exact le_rfl
        · exact hn _ _
  have hout : (∑ c, q T c)-q T T ≤ -(∑ c, q T c*(L c-L T)) := by
    have h : (∑ c, q T c)-(∑ c, if c=T then q T T else 0) ≤
        ∑ c, -(q T c*(L c-L T)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : c=T
      · subst c; simp [hT]
      · simp only [hc,ite_false,sub_zero,hT]
        have hh := hL c hc
        nlinarith [hn T c]
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_neg_distrib] using h
  rw [← hb T] at hin
  linarith

end SharedResourceRealizations
