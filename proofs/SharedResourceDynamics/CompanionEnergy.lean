module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SharedResourceDynamics

noncomputable def quarticCompanion (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,1,0,0; 0,0,1,0; 0,0,0,1; -d,-c,-b,-a]

/-- A polynomial Hermite energy for the fourth-order companion equation.
Its positivity follows from the third Hurwitz determinant. -/
noncomputable def companionEnergy (a b c d : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  c*d*x 0^2+2*a*d*x 0*x 2+(a*b-c)*x 2^2+
  (b*c-a*d)*x 1^2+2*c*x 1*x 3+a*x 3^2

noncomputable def companionEnergyDerivative (a b c d : ℝ)
    (x v : Fin 4 → ℝ) : ℝ :=
  2*(c*d*x 0*v 0+a*d*(x 0*v 2+x 2*v 0)+(a*b-c)*x 2*v 2+
    (b*c-a*d)*x 1*v 1+c*(x 1*v 3+x 3*v 1)+a*x 3*v 3)

theorem companion_energy_squares (a b c d : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (x : Fin 4 → ℝ) :
    companionEnergy a b c d x=
      c*d*(x 0+(a/c)*x 2)^2+((a*b*c-c^2-a^2*d)/c)*x 2^2+
      a*(x 3+(c/a)*x 1)^2+((a*b*c-c^2-a^2*d)/a)*x 1^2 := by
  dsimp [companionEnergy]
  field_simp
  ring

theorem companion_energy_nonneg (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hΔ : 0 < a*b*c-c^2-a^2*d) (x : Fin 4 → ℝ) :
    0 ≤ companionEnergy a b c d x := by
  rw [companion_energy_squares a b c d ha.ne' hc.ne']
  positivity

theorem companion_energy_positive (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hΔ : 0 < a*b*c-c^2-a^2*d) (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < companionEnergy a b c d x := by
  rw [companion_energy_squares a b c d ha.ne' hc.ne']
  have hcd : 0 < c*d := mul_pos hc hd
  have hqa : 0 < (a*b*c-c^2-a^2*d)/a := div_pos hΔ ha
  have hqc : 0 < (a*b*c-c^2-a^2*d)/c := div_pos hΔ hc
  have h0 : 0 ≤ c*d*(x 0+(a/c)*x 2)^2 := by positivity
  have h1 : 0 ≤ ((a*b*c-c^2-a^2*d)/c)*x 2^2 := by positivity
  have h2 : 0 ≤ a*(x 3+(c/a)*x 1)^2 := by positivity
  have h3 : 0 ≤ ((a*b*c-c^2-a^2*d)/a)*x 1^2 := by positivity
  by_cases hx1 : x 1=0
  · by_cases hx2 : x 2=0
    · by_cases hx0 : x 0=0
      · have hx3 : x 3 ≠ 0 := by
          intro h
          apply hx
          funext i
          fin_cases i <;> simp_all
        have ht : 0 < a*(x 3+(c/a)*x 1)^2 := by
          rw [hx1]
          simpa using mul_pos ha (sq_pos_of_ne_zero hx3)
        linarith
      · have ht : 0 < c*d*(x 0+(a/c)*x 2)^2 := by
          rw [hx2]
          simpa using mul_pos hcd (sq_pos_of_ne_zero hx0)
        linarith
    · have ht : 0 < ((a*b*c-c^2-a^2*d)/c)*x 2^2 :=
        mul_pos hqc (sq_pos_of_ne_zero hx2)
      linarith
  · have ht : 0 < ((a*b*c-c^2-a^2*d)/a)*x 1^2 :=
      mul_pos hqa (sq_pos_of_ne_zero hx1)
    linarith

theorem companion_energy_dissipation (a b c d : ℝ) (x : Fin 4 → ℝ) :
    companionEnergyDerivative a b c d x ((quarticCompanion a b c d).mulVec x)=
      -2*(c*x 1+a*x 3)^2 := by
  simp [companionEnergyDerivative,quarticCompanion,Matrix.mulVec,
    Matrix.vecHead,Matrix.vecTail]
  ring

/-- Rows are the output l=(0,c,0,a), lC, lC² and lC³. -/
noncomputable def quarticObservation (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,c,0,a;
    -a*d,-a*c,c-a*b,-a^2;
    a^2*d,a*(a*c-d),a*(a*b-c),a*(a^2-b)+c;
    -a^3*d+a*b*d-c*d,-a^3*c+a^2*d+a*b*c-c^2,
    -a^3*b+a^2*c+a*b^2-a*d-b*c,-a^4+2*a^2*b-2*a*c]

theorem quartic_observation_det (a b c d : ℝ) :
    (quarticObservation a b c d).det=d*(a*b*c-c^2-a^2*d)^2 := by
  simp [quarticObservation,Matrix.det_succ_row_zero,Fin.sum_univ_succ,
    Fin.succAbove]
  ring

theorem quartic_observation_det_positive (a b c d : ℝ)
    (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d) :
    0 < (quarticObservation a b c d).det := by
  rw [quartic_observation_det]
  exact mul_pos hd (sq_pos_of_ne_zero hΔ.ne')

end SharedResourceDynamics
