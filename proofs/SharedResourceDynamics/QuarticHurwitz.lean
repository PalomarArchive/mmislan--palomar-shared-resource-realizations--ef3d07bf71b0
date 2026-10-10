module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SharedResourceDynamics

/-!
An elementary quartic root criterion derived directly from the coefficient
inequalities used by the companion energy construction.
-/

theorem quartic_real_imag_contradiction (a b c d x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hΔ : 0 < a*b*c-c^2-a^2*d) (hx : 0 ≤ x)
    (hR : y^4-(6*x^2+3*a*x+b)*y^2+(x^4+a*x^3+b*x^2+c*x+d)=0)
    (hI : y*(4*x^3+3*a*x^2+2*b*x+c-(4*x+a)*y^2)=0) : False := by
  let Δ := a*b*c-c^2-a^2*d
  let η := b^2+a*c-4*d
  have hΔ' : 0 < Δ := hΔ
  have hidentity : a^2*η=(a*b-2*c)^2+4*Δ+a^3*c := by dsimp [η,Δ]; ring
  have hproduct : 0 < a^2*η := by
    rw [hidentity]
    positivity
  have hη : 0 < η := by
    by_contra h
    have hle : η ≤ 0 := le_of_not_gt h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hle
    linarith
  rcases mul_eq_zero.mp hI with hy | hN
  · have hpositive : 0 < x^4+a*x^3+b*x^2+c*x+d := by positivity
    simp only [hy,zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_sub] at hR
    linarith
  · let N := 4*x^3+3*a*x^2+2*b*x+c
    let D := 4*x+a
    let P := 64*x^6+96*a*x^5+(48*a^2+32*b)*x^4+(8*a^3+32*a*b)*x^3+
      (8*a^2*b+4*η)*x^2+2*a*η*x+Δ
    have hpositive : 0 < P := by dsimp [P]; positivity
    have hid : P = -D^2*(y^4-(6*x^2+3*a*x+b)*y^2+
        (x^4+a*x^3+b*x^2+c*x+d))-
        (N-D*y^2)*(D*y^2+N-D*(6*x^2+3*a*x+b)) := by
      dsimp [P,N,D,η,Δ]
      ring
    have hN' : N-D*y^2=0 := hN
    rw [hR,hN'] at hid
    simp only [mul_zero,zero_sub] at hid
    linarith

/-- Positive quartic coefficients and the strict third Hurwitz determinant
force the real part of every complex root to be negative. -/
theorem quartic_roots_negative_real (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hΔ : 0 < a*b*c-c^2-a^2*d) (root : ℂ)
    (h : root^4+(a:ℂ)*root^3+(b:ℂ)*root^2+(c:ℂ)*root+(d:ℂ)=0) : root.re < 0 := by
  by_contra hneg
  have hx : 0 ≤ root.re := le_of_not_gt hneg
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_succ,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] at hre him
  have hR : root.im^4-(6*root.re^2+3*a*root.re+b)*root.im^2+
      (root.re^4+a*root.re^3+b*root.re^2+c*root.re+d)=0 := by
    linear_combination hre
  have hI : root.im*(4*root.re^3+3*a*root.re^2+2*b*root.re+c-
      (4*root.re+a)*root.im^2)=0 := by linear_combination him
  exact quartic_real_imag_contradiction a b c d root.re root.im ha hb hc hd hΔ hx hR hI

end SharedResourceDynamics
