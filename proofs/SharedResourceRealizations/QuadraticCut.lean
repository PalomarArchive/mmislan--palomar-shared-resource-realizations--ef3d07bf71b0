module
public import proofs.SharedResourceRealizations.ScalarAlgebra

@[expose] public section

namespace SharedResourceRealizations

noncomputable def quadraticCut (p q t : ℝ) : ℝ :=
  (-q+Real.sqrt (q^2-4*p*t))/(2*p)

theorem quadraticCut_spec (p q t : ℝ) (hp : 0 < p) (ht : t < 0) :
    0 < quadraticCut p q t ∧ p*(quadraticCut p q t)^2+q*quadraticCut p q t+t=0 := by
  have hpt := mul_neg_of_pos_of_neg hp ht
  have hd : 0 ≤ q^2-4*p*t := by nlinarith [sq_nonneg q]
  have hs := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (q^2-4*p*t)
  have hq : q < Real.sqrt (q^2-4*p*t) := by
    by_contra h
    have hle := le_of_not_gt h
    have hm := mul_nonneg (show 0 ≤ q-Real.sqrt (q^2-4*p*t) by linarith)
      (show 0 ≤ q+Real.sqrt (q^2-4*p*t) by linarith)
    nlinarith
  constructor
  · exact div_pos (by linarith) (by linarith)
  · unfold quadraticCut
    field_simp [hp.ne']
    ring_nf at hs ⊢
    linear_combination hs

theorem quadraticCut_sign (p q t z : ℝ) (hp : 0 < p) (ht : t < 0) (hz : 0 ≤ z) :
    p*z^2+q*z+t ≤ 0 ↔ z ≤ quadraticCut p q t := by
  obtain ⟨hr,heq⟩ := quadraticCut_spec p q t hp ht
  have hpr : 0 < p*quadraticCut p q t+q := by
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt h)
    nlinarith
  have hf : 0 < p*(z+quadraticCut p q t)+q := by
    nlinarith [mul_nonneg hp.le hz]
  have hid : p*z^2+q*z+t = (z-quadraticCut p q t)*(p*(z+quadraticCut p q t)+q) := by
    nlinarith [heq]
  rw [hid]
  constructor
  · intro h
    by_contra hn
    have hm := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hf
    linarith
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hf.le

noncomputable def cutP {I : Type*} (p : Rates I) (i : I) : ℝ :=
  p.b i+p.e i*(p.a i+2*p.b i)^2
noncomputable def cutQ {I : Type*} (p : Rates I) (i : I) : ℝ :=
  (3-p.e i)*(p.a i+2*p.b i)-4*(p.a i+p.b i)
noncomputable def cutT {I : Type*} (p : Rates I) (i : I) : ℝ :=
  -2*p.a i-2*p.e i*(p.a i+2*p.b i)
noncomputable def upperCut {I : Type*} (p : Rates I) (i : I) : ℝ :=
  quadraticCut (cutP p i) (cutQ p i) (cutT p i)

theorem cut_coefficients {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) :
    0 < cutP p i ∧ cutT p i < 0 := by
  have ha := (hp.1 i).1
  have hb := (hp.1 i).2.1
  have he := (hp.1 i).2.2
  dsimp [cutP,cutT]
  constructor
  · positivity
  · have hc : 0 < p.a i+2*p.b i := by linarith
    nlinarith [mul_pos he hc]

theorem upperCut_pos {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) : 0 < upperCut p i :=
  (quadraticCut_spec _ _ _ (cut_coefficients p hp i).1 (cut_coefficients p hp i).2).1

theorem cut_polynomial_identity {I : Type*} (p : Rates I) (i : I) (z : ℝ) (hz : 0 ≤ z) :
    (p.e i*(z*reducedB p i z)^2+z*reducedB p i z-privateT p i z)*(z+2)^2=
      cutP p i*z^2+cutQ p i*z+cutT p i := by
  dsimp [cutP,cutQ,cutT,privateT,reducedB]
  field_simp [show z+2 ≠ 0 by linarith]
  ring

theorem current_cut_iff {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) (z : ℝ)
    (hz : 0 ≤ z) : 0 ≤ reducedK p i z ↔ z ≤ upperCut p i := by
  have hA := reducedA_equation p hp i z hz
  have ha := reducedA_pos p hp i z hz
  have hb := reducedB_pos p hp i z hz
  have he := (hp.1 i).2.2
  have hf : 0 < 1+p.e i*(z*reducedB p i z+reducedA p i z) := by positivity
  have hs : 0 < (z+2)^2 := by apply sq_pos_of_pos; linarith
  have hdiff : p.e i*(z*reducedB p i z)^2+z*reducedB p i z-privateT p i z=
      (z*reducedB p i z-reducedA p i z)*(1+p.e i*(z*reducedB p i z+reducedA p i z)) := by
    nlinarith [hA]
  have hid := cut_polynomial_identity p i z hz
  have hsign : 0 ≤ reducedK p i z ↔ cutP p i*z^2+cutQ p i*z+cutT p i ≤ 0 := by
    rw [← hid,hdiff]
    dsimp [reducedK]
    constructor
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hf.le) hs.le
    · intro h
      by_contra hn
      have hm := mul_pos (mul_pos (show 0 < z*reducedB p i z-reducedA p i z by linarith) hf) hs
      linarith
  exact hsign.trans (quadraticCut_sign _ _ _ z (cut_coefficients p hp i).1 (cut_coefficients p hp i).2 hz)

end SharedResourceRealizations
