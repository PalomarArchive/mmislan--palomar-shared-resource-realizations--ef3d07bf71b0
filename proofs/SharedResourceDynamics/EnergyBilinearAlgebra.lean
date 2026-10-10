module
public import proofs.SharedResourceDynamics.BlockEnergy

@[expose] public section

namespace SharedResourceDynamics

theorem companion_step_add (a b c d : ℝ) (x y : Fin 4 → ℝ) :
    companionStep a b c d (x+y)=companionStep a b c d x+companionStep a b c d y := by
  funext k
  fin_cases k
  · simp [companionStep]
  · simp [companionStep]
  · simp [companionStep]
  · simp [companionStep,mul_add]
    ring

theorem companion_orbit_add (a b c d : ℝ) (x y : Fin 4 → ℝ) (k : ℕ) :
    companionOrbit a b c d (x+y) k=companionOrbit a b c d x k+companionOrbit a b c d y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [companionOrbit,ih,companion_step_add]; rfl

theorem companion_derivative_add_left (a b c d : ℝ) (x y v : Fin 4 → ℝ) :
    companionEnergyDerivative a b c d (x+y) v=
      companionEnergyDerivative a b c d x v+companionEnergyDerivative a b c d y v := by
  simp [companionEnergyDerivative,add_mul,mul_add]
  ring

theorem companion_derivative_smul_left (a b c d r : ℝ) (x v : Fin 4 → ℝ) :
    companionEnergyDerivative a b c d (r • x) v=r*companionEnergyDerivative a b c d x v := by
  simp [companionEnergyDerivative,smul_eq_mul]
  ring

theorem companion_derivative_symm (a b c d : ℝ) (x v : Fin 4 → ℝ) :
    companionEnergyDerivative a b c d x v=companionEnergyDerivative a b c d v x := by
  dsimp [companionEnergyDerivative]
  ring

theorem companion_derivative_diagonal (a b c d : ℝ) (x : Fin 4 → ℝ) :
    companionEnergyDerivative a b c d x x=2*companionEnergy a b c d x := by
  dsimp [companionEnergyDerivative,companionEnergy]
  ring

theorem strict_derivative_add_left (a b c d : ℝ) (x y v : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d (x+y) v=
      strictCompanionDerivative a b c d x v+strictCompanionDerivative a b c d y v := by
  simp [strictCompanionDerivative,companion_orbit_add,companion_derivative_add_left,
    Finset.sum_add_distrib]

theorem strict_derivative_smul_left (a b c d r : ℝ) (x v : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d (r • x) v=r*strictCompanionDerivative a b c d x v := by
  simp [strictCompanionDerivative,companion_orbit_smul,companion_derivative_smul_left,
    ← Finset.mul_sum]

theorem strict_derivative_symm (a b c d : ℝ) (x v : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d x v=strictCompanionDerivative a b c d v x := by
  unfold strictCompanionDerivative
  exact Finset.sum_congr rfl (fun _ _ => companion_derivative_symm _ _ _ _ _ _)

theorem strict_derivative_diagonal (a b c d : ℝ) (x : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d x x=2*strictCompanionEnergy a b c d x := by
  simp [strictCompanionDerivative,strictCompanionEnergy,companion_derivative_diagonal,
    ← Finset.mul_sum]

theorem matrix_lift_add {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (x y : S → ℝ) (s : S) :
    matrixQuarticLift M (x+y) s=matrixQuarticLift M x s+matrixQuarticLift M y s := by
  funext k
  fin_cases k <;> simp [matrixQuarticLift,Matrix.mulVec_add]

theorem matrix_derivative_add_left {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) (x y v : S → ℝ) :
    matrixQuarticDerivative M a b c d (x+y) v=
      matrixQuarticDerivative M a b c d x v+matrixQuarticDerivative M a b c d y v := by
  simp [matrixQuarticDerivative,matrix_lift_add,strict_derivative_add_left,Finset.sum_add_distrib]

theorem matrix_derivative_smul_left {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d r : ℝ) (x v : S → ℝ) :
    matrixQuarticDerivative M a b c d (r • x) v=r*matrixQuarticDerivative M a b c d x v := by
  simp [matrixQuarticDerivative,matrix_lift_smul,strict_derivative_smul_left,← Finset.mul_sum]

theorem matrix_derivative_symm {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) (x v : S → ℝ) :
    matrixQuarticDerivative M a b c d x v=matrixQuarticDerivative M a b c d v x := by
  unfold matrixQuarticDerivative
  exact Finset.sum_congr rfl (fun _ _ => strict_derivative_symm _ _ _ _ _ _)

theorem matrix_derivative_diagonal {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) (x : S → ℝ) :
    matrixQuarticDerivative M a b c d x x=2*matrixQuarticEnergy M a b c d x := by
  simp [matrixQuarticDerivative,matrixQuarticEnergy,strict_derivative_diagonal,← Finset.mul_sum]

theorem second_derivative_add_left {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) (x y v : S → ℝ) :
    matrixSecondDerivative M b (x+y) v=matrixSecondDerivative M b x v+matrixSecondDerivative M b y v := by
  simp [matrixSecondDerivative,Matrix.mulVec_add,add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem second_derivative_smul_left {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b r : ℝ) (x v : S → ℝ) :
    matrixSecondDerivative M b (r • x) v=r*matrixSecondDerivative M b x v := by
  unfold matrixSecondDerivative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [Matrix.mulVec_smul,smul_eq_mul]
  ring

theorem second_derivative_symm {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) (x v : S → ℝ) :
    matrixSecondDerivative M b x v=matrixSecondDerivative M b v x := by
  unfold matrixSecondDerivative
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem second_derivative_diagonal {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) (x : S → ℝ) :
    matrixSecondDerivative M b x x=2*matrixSecondEnergy M b x := by
  unfold matrixSecondDerivative matrixSecondEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem tuple_four_add (x y : ℝ × (ℝ × (ℝ × ℝ))) : tupleFour (x+y)=tupleFour x+tupleFour y := by
  funext k
  fin_cases k <;> simp [tupleFour]

theorem tuple_four_smul (r : ℝ) (x : ℝ × (ℝ × (ℝ × ℝ))) : tupleFour (r • x)=r • tupleFour x := by
  funext k
  fin_cases k <;> simp [tupleFour]

theorem block_transverse_add {I : Type*} [Fintype I] (x y : BlockVector I) (i : I) :
    blockTransverse (x+y) i=blockTransverse x i+blockTransverse y i := by
  funext k
  fin_cases k <;> simp [blockTransverse]

theorem block_transverse_smul {I : Type*} [Fintype I] (r : ℝ) (x : BlockVector I) (i : I) :
    blockTransverse (r • x) i=r • blockTransverse x i := by
  funext k
  fin_cases k <;> simp [blockTransverse]

theorem block_derivative_add_left {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (x y v : BlockVector I) :
    blockEnergyDerivative w z e D u t d (x+y) v=
      blockEnergyDerivative w z e D u t d x v+blockEnergyDerivative w z e D u t d y v := by
  simp [blockEnergyDerivative,averageEnergyDerivative,transverseEnergyDerivative,
    tuple_four_add,block_transverse_add,matrix_derivative_add_left,second_derivative_add_left,
    Finset.sum_add_distrib]
  ring

theorem block_derivative_smul_left {I : Type*} [Fintype I]
    (w z e D u t d r : ℝ) (x v : BlockVector I) :
    blockEnergyDerivative w z e D u t d (r • x) v=r*blockEnergyDerivative w z e D u t d x v := by
  simp [blockEnergyDerivative,averageEnergyDerivative,transverseEnergyDerivative,
    tuple_four_smul,block_transverse_smul,matrix_derivative_smul_left,second_derivative_smul_left,
    ← Finset.mul_sum]
  ring

theorem block_derivative_symm {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (x v : BlockVector I) :
    blockEnergyDerivative w z e D u t d x v=blockEnergyDerivative w z e D u t d v x := by
  unfold blockEnergyDerivative averageEnergyDerivative transverseEnergyDerivative
  rw [matrix_derivative_symm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => second_derivative_symm _ _ _ _)

theorem block_derivative_diagonal {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (x : BlockVector I) :
    blockEnergyDerivative w z e D u t d x x=2*blockEnergy w z e D u t d x := by
  simp [blockEnergyDerivative,blockEnergy,averageEnergyDerivative,averageEnergy,
    transverseEnergyDerivative,transverseEnergy,matrix_derivative_diagonal,second_derivative_diagonal,
    ← Finset.mul_sum]
  ring

end SharedResourceDynamics
