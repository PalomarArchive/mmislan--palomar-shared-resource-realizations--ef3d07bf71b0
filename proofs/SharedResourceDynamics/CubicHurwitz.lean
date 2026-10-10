module
public import Mathlib

@[expose] public section

namespace SharedResourceDynamics

/-- A cubic root criterion used for the stable complement of the middle
equilibrium. No nonlinear instability conclusion is assumed here. -/
theorem cubic_roots_negative_real (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hΔ : c < a*b) (root : ℂ)
    (h : root^3+(a:ℂ)*root^2+(b:ℂ)*root+(c:ℂ)=0) : root.re < 0 := by
  by_contra hneg
  have hx : 0 ≤ root.re := le_of_not_gt hneg
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_succ,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] at hre him
  have hR : root.re^3+a*root.re^2+b*root.re+c-(3*root.re+a)*root.im^2=0 := by
    linear_combination hre
  have hI : root.im*(3*root.re^2+2*a*root.re+b-root.im^2)=0 := by
    linear_combination him
  rcases mul_eq_zero.mp hI with hy | heq
  · have hpos : 0 < root.re^3+a*root.re^2+b*root.re+c := by positivity
    rw [hy] at hR
    norm_num at hR
    linarith
  · have hcancel : 8*root.re^3+8*a*root.re^2+2*(a^2+b)*root.re+(a*b-c)=0 := by
      linear_combination -hR+(3*root.re+a)*heq
    have hpos : 0 < 8*root.re^3+8*a*root.re^2+2*(a^2+b)*root.re+(a*b-c) := by
      have hconstant : 0 < a*b-c := sub_pos.mpr hΔ
      positivity
    linarith

theorem middle_stable_complement_coefficients (r : ℝ) (hr : 0 < r) :
    0 < (773/30+r) ∧ 0 < (1807/10+(773/30)*r+r^2) ∧
    0 < (7661/30+(1807/10)*r+(773/30)*r^2+r^3) ∧
    (7661/30+(1807/10)*r+(773/30)*r^2+r^3) <
      (773/30+r)*(1807/10+(773/30)*r+r^2) := by
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  have hid : (773/30+r)*(1807/10+(773/30)*r+r^2)-
      (7661/30+(1807/10)*r+(773/30)*r^2+r^3)=
      440067/100+(773/30)^2*r+(773/30)*r^2 := by ring
  have hpos : 0 < 440067/100+(773/30)^2*r+(773/30)*r^2 := by positivity
  linarith

end SharedResourceDynamics
