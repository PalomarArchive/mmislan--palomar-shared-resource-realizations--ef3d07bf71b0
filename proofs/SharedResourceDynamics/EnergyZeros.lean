module
public import proofs.SharedResourceDynamics.MatrixQuadraticEnergy

@[expose] public section

namespace SharedResourceDynamics

theorem companion_orbit_zero (a b c d : ℝ) (k : ℕ) :
    companionOrbit a b c d 0 k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [companionOrbit,ih,companionStep]

@[simp] theorem strict_energy_zero (a b c d : ℝ) : strictCompanionEnergy a b c d 0=0 := by
  simp [strictCompanionEnergy,companion_orbit_zero,companionEnergy]

@[simp] theorem strict_derivative_zero (a b c d : ℝ) (v : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d 0 v=0 := by
  simp [strictCompanionDerivative,companion_orbit_zero,companionEnergyDerivative]

@[simp] theorem matrix_lift_zero {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ) (s : S) :
    matrixQuarticLift M 0 s=0 := by
  funext k
  fin_cases k <;> simp [matrixQuarticLift]

@[simp] theorem matrix_energy_zero {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) : matrixQuarticEnergy M a b c d 0=0 := by
  simp [matrixQuarticEnergy]

@[simp] theorem matrix_derivative_zero {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) (v : S → ℝ) :
    matrixQuarticDerivative M a b c d 0 v=0 := by
  simp [matrixQuarticDerivative]

@[simp] theorem second_energy_zero {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) : matrixSecondEnergy M b 0=0 := by
  simp [matrixSecondEnergy]

@[simp] theorem second_derivative_zero {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) (v : S → ℝ) : matrixSecondDerivative M b 0 v=0 := by
  simp [matrixSecondDerivative]

end SharedResourceDynamics
