module
public import proofs.SharedResourceRealizations.ScalarAlgebra

@[expose] public section

namespace SharedResourceRealizations

noncomputable def lowerCut {I : Type*} (p : Rates I) (i : I) : ℝ :=
  if p.e i ≤ 1 then 0 else
    (p.a i+2*p.b i)*(p.e i-1)/(p.e i*(p.a i+p.b i)^2)-2

theorem reservoir_cut_iff {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) (z : ℝ)
    (hz : 0 ≤ z) :
    p.e i*(reducedB p i z-(reducedA p i z)^2) ≤ reducedB p i z ↔ lowerCut p i ≤ z := by
  have he := (hp.1 i).2.2
  have ha := (hp.1 i).1
  have hb := (hp.1 i).2.1
  have hA := reducedA_pos p hp i z hz
  have hB := reducedB_pos p hp i z hz
  have heq := reducedA_equation p hp i z hz
  dsimp [privateT] at heq
  have hbudget : p.e i*(reducedB p i z-(reducedA p i z)^2) ≤ reducedB p i z ↔
      reducedA p i z ≤ p.a i+p.b i := by constructor <;> intro h <;> nlinarith [heq]
  rw [hbudget]
  by_cases hsmall : p.e i ≤ 1
  · rw [lowerCut,ite_eq_left hsmall]
    have hneg := mul_nonpos_of_nonpos_of_nonneg (show p.e i-1 ≤ 0 by linarith) hB.le
    have hsq := mul_nonneg he.le (sq_nonneg (reducedA p i z))
    exact iff_of_true (by linarith) hz
  · rw [lowerCut,ite_eq_right hsmall]
    have hs : 0 < p.a i+p.b i := by linarith
    have hd : 0 < z+2 := by linarith
    have hE : 0 < p.e i*(p.a i+p.b i)^2 := mul_pos he (sq_pos_of_pos hs)
    have hF : 0 < 1+p.e i*(p.a i+p.b i+reducedA p i z) := by positivity
    have hdiff : (p.a i+p.b i-reducedA p i z)*
        (1+p.e i*(p.a i+p.b i+reducedA p i z)) =
        p.e i*(p.a i+p.b i)^2-(p.e i-1)*reducedB p i z := by nlinarith [heq]
    have hrel : (p.e i*(p.a i+p.b i)^2-(p.e i-1)*reducedB p i z)*(z+2)=
        p.e i*(p.a i+p.b i)^2*(z-((p.a i+2*p.b i)*(p.e i-1)/
          (p.e i*(p.a i+p.b i)^2)-2)) := by
      dsimp [reducedB]
      field_simp [hd.ne',hE.ne']
      ring
    have hsign : 0 ≤ p.a i+p.b i-reducedA p i z ↔
        0 ≤ z-((p.a i+2*p.b i)*(p.e i-1)/(p.e i*(p.a i+p.b i)^2)-2) := by
      calc
        _ ↔ 0 ≤ (p.a i+p.b i-reducedA p i z)*
            (1+p.e i*(p.a i+p.b i+reducedA p i z)) :=
          (mul_nonneg_iff_of_pos_right hF).symm
        _ ↔ 0 ≤ (p.e i*(p.a i+p.b i)^2-(p.e i-1)*reducedB p i z)*(z+2) := by
          rw [hdiff,mul_nonneg_iff_of_pos_right hd]
        _ ↔ _ := by rw [hrel,mul_nonneg_iff_of_pos_left hE]
    simpa only [sub_nonneg] using hsign

end SharedResourceRealizations
