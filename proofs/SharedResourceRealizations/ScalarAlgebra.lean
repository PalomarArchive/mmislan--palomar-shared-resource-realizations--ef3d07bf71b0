module
public import proofs.SharedResourceRealizations.Source

@[expose] public section

namespace SharedResourceRealizations

noncomputable def positiveRoot (e T : ℝ) : ℝ :=
  2*T/(1+Real.sqrt (1+4*e*T))

theorem positiveRoot_pos (e T : ℝ) (hT : 0 < T) : 0 < positiveRoot e T := by
  apply div_pos (by linarith)
  linarith [Real.sqrt_nonneg (1+4*e*T)]

theorem positiveRoot_equation (e T : ℝ) (he : 0 ≤ e) (hT : 0 ≤ T) :
    e*(positiveRoot e T)^2+positiveRoot e T=T := by
  have hs := Real.sq_sqrt (show 0 ≤ 1+4*e*T by nlinarith [mul_nonneg he hT])
  have hd : 1+Real.sqrt (1+4*e*T) ≠ 0 := by
    linarith [Real.sqrt_nonneg (1+4*e*T)]
  unfold positiveRoot
  field_simp [hd]
  ring_nf at hs ⊢
  linear_combination -T*hs

theorem positiveRoot_unique (e T A : ℝ) (he : 0 ≤ e) (hT : 0 < T)
    (hA : 0 ≤ A) (hEq : e*A^2+A=T) : A=positiveRoot e T := by
  have hr := positiveRoot_equation e T he hT.le
  have hp := positiveRoot_pos e T hT
  have hf : 0 < 1+e*(A+positiveRoot e T) := by positivity
  have hm : (A-positiveRoot e T)*(1+e*(A+positiveRoot e T))=0 := by
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hf.ne')

noncomputable def reducedB {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  (p.a i+2*p.b i)/(z+2)
noncomputable def privateT {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  p.a i+p.b i+(p.e i-1)*reducedB p i z
noncomputable def reducedA {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  positiveRoot (p.e i) (privateT p i z)
noncomputable def reducedK {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  reducedA p i z-z*reducedB p i z
noncomputable def sharedG {I : Type*} (p : Rates I) (z : ℝ) : ℝ :=
  (p.v*(1+2*p.d)*z^2-p.u*(1-p.d)*z)/(2+p.d)
noncomputable def residual {I : Type*} [Fintype I] (p : Rates I) (z : ℝ) : ℝ :=
  sharedG p z-∑ i, reducedK p i z

theorem reducedB_pos {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) (z : ℝ)
    (hz : 0 ≤ z) : 0 < reducedB p i z := by
  apply div_pos
  · linarith [(hp.1 i).1,(hp.1 i).2.1]
  · linarith

theorem reducedB_identity {I : Type*} (p : Rates I) (i : I) (z : ℝ) (hz : 0 ≤ z) :
    z*reducedB p i z+2*reducedB p i z=p.a i+2*p.b i := by
  dsimp [reducedB]
  field_simp [show z+2 ≠ 0 by linarith]

theorem privateT_pos {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) (z : ℝ)
    (hz : 0 ≤ z) : 0 < privateT p i z := by
  have hB := reducedB_pos p hp i z hz
  have hId := reducedB_identity p i z hz
  have he := (hp.1 i).2.2
  have ha := (hp.1 i).1
  have hb := (hp.1 i).2.1
  have h := mul_nonneg hz hB.le
  dsimp [privateT]
  nlinarith [mul_pos he hB]

theorem reducedA_pos {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) (z : ℝ)
    (hz : 0 ≤ z) : 0 < reducedA p i z :=
  positiveRoot_pos _ _ (privateT_pos p hp i z hz)

theorem reducedA_equation {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) (z : ℝ)
    (hz : 0 ≤ z) : p.e i*(reducedA p i z)^2+reducedA p i z=privateT p i z :=
  positiveRoot_equation _ _ (hp.1 i).2.2.le (privateT_pos p hp i z hz).le

theorem private_current_strict {I : Type*} (p : Rates I) (hp : p.Positive) (i : I)
    (z₁ z₂ : ℝ) (hz₁ : 0 ≤ z₁) (hzz : z₁ < z₂) :
    reducedK p i z₂ < reducedK p i z₁ := by
  have hz₂ : 0 ≤ z₂ := by linarith
  have hBlt : reducedB p i z₂ < reducedB p i z₁ := by
    apply div_lt_div_of_pos_left
    · linarith [(hp.1 i).1,(hp.1 i).2.1]
    · linarith
    · linarith
  have ha1 := reducedA_pos p hp i z₁ hz₁
  have ha2 := reducedA_pos p hp i z₂ hz₂
  have he := (hp.1 i).2.2
  have heq1 := reducedA_equation p hp i z₁ hz₁
  have heq2 := reducedA_equation p hp i z₂ hz₂
  have hb1 := reducedB_identity p i z₁ hz₁
  have hb2 := reducedB_identity p i z₂ hz₂
  have hF : 0 < 1+p.e i*(reducedA p i z₁+reducedA p i z₂) := by positivity
  have hN : 0 < 1+p.e i+2*p.e i*(reducedA p i z₁+reducedA p i z₂) := by positivity
  have hdiff : (reducedK p i z₂-reducedK p i z₁)*
      (1+p.e i*(reducedA p i z₁+reducedA p i z₂)) =
      (reducedB p i z₂-reducedB p i z₁)*
      (1+p.e i+2*p.e i*(reducedA p i z₁+reducedA p i z₂)) := by
    dsimp [reducedK,privateT] at *
    linear_combination heq2-heq1-(1+p.e i*(reducedA p i z₁+reducedA p i z₂))*(hb2-hb1)
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hBlt) hN
  rw [← hdiff] at hn
  by_contra h
  have hnon : 0 ≤ reducedK p i z₂-reducedK p i z₁ := sub_nonneg.mpr (le_of_not_gt h)
  linarith [mul_nonneg hnon hF.le]

end SharedResourceRealizations
