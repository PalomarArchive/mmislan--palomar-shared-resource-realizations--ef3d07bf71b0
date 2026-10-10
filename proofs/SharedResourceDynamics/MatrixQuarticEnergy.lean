module
public import proofs.SharedResourceDynamics.CompanionCalculus
public import proofs.SharedResourceDynamics.BlockSpectrum

@[expose] public section

namespace SharedResourceDynamics
open Polynomial SharedResourceRealizations

noncomputable def matrixQuarticLift {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (x : S → ℝ) (s : S) : Fin 4 → ℝ :=
  ![x s,(M.mulVec x) s,((M^2).mulVec x) s,((M^3).mulVec x) s]

/-- Cayley-Hamilton supplies the annihilator needed by the companion lift. -/
theorem quartic_matrix_annihilator {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ)
    (hchar : M.charpoly=X^4+C a*X^3+C b*X^2+C c*X+C d) :
    M^4+a • M^3+b • M^2+c • M+d • 1=0 := by
  have h := Matrix.aeval_self_charpoly M
  rw [hchar] at h
  simpa only [map_add,map_mul,map_pow,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] using h

theorem quartic_lift_intertwines {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ)
    (hchar : M.charpoly=X^4+C a*X^3+C b*X^2+C c*X+C d)
    (x : S → ℝ) (s : S) :
    matrixQuarticLift M (M.mulVec x) s=companionStep a b c d (matrixQuarticLift M x s) := by
  have h := congrArg (fun N : Matrix S S ℝ => N.mulVec x s)
    (quartic_matrix_annihilator M a b c d hchar)
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.zero_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  funext k
  fin_cases k
  · simp [matrixQuarticLift,companionStep]
  · simp [matrixQuarticLift,companionStep,Matrix.mulVec_mulVec,pow_succ]
  · simp [matrixQuarticLift,companionStep,Matrix.mulVec_mulVec,pow_succ]
  · simp [matrixQuarticLift,companionStep,Matrix.mulVec_mulVec]
    rw [← pow_succ]
    linear_combination h

noncomputable def matrixQuarticEnergy {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) (x : S → ℝ) : ℝ :=
  ∑ s,strictCompanionEnergy a b c d (matrixQuarticLift M x s)

noncomputable def matrixQuarticDerivative {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) (x v : S → ℝ) : ℝ :=
  ∑ s,strictCompanionDerivative a b c d (matrixQuarticLift M x s) (matrixQuarticLift M v s)

theorem matrix_quartic_lift_ne_zero {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (x : S → ℝ) {s : S} (hs : x s ≠ 0) :
    matrixQuarticLift M x s ≠ 0 := by
  intro h
  apply hs
  simpa [matrixQuarticLift] using congrFun h 0

theorem strict_companion_nonneg (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d)
    (x : Fin 4 → ℝ) : 0 ≤ strictCompanionEnergy a b c d x :=
  Finset.sum_nonneg (fun _ _ => companion_energy_nonneg a b c d ha hc hd hΔ _)

theorem matrix_quartic_positive {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d)
    (x : S → ℝ) (hx : x ≠ 0) : 0 < matrixQuarticEnergy M a b c d x := by
  classical
  obtain ⟨s,hs⟩ : ∃ s,x s ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hpos := strict_companion_positive a b c d ha hc hd hΔ
    (matrixQuarticLift M x s) (matrix_quartic_lift_ne_zero M x hs)
  have hle := Finset.single_le_sum
    (f := fun j : S => strictCompanionEnergy a b c d (matrixQuarticLift M x j))
    (fun j (_ : j ∈ (Finset.univ : Finset S)) =>
      strict_companion_nonneg a b c d ha hc hd hΔ (matrixQuarticLift M x j)) (Finset.mem_univ s)
  exact hpos.trans_le hle

theorem strict_companion_derivative_nonpos (a b c d : ℝ) (x : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d x (companionStep a b c d x) ≤ 0 := by
  rw [strict_companion_dissipation]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem matrix_quartic_negative {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ)
    (hchar : M.charpoly=X^4+C a*X^3+C b*X^2+C c*X+C d)
    (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d) (x : S → ℝ) (hx : x ≠ 0) :
    matrixQuarticDerivative M a b c d x (M.mulVec x) < 0 := by
  classical
  obtain ⟨s,hs⟩ : ∃ s,x s ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hpos := neg_pos.mpr (strict_companion_negative a b c d hd hΔ
    (matrixQuarticLift M x s) (matrix_quartic_lift_ne_zero M x hs))
  have hle := Finset.single_le_sum
    (f := fun j : S => -strictCompanionDerivative a b c d
      (matrixQuarticLift M x j) (companionStep a b c d (matrixQuarticLift M x j)))
    (fun j (_ : j ∈ (Finset.univ : Finset S)) => neg_nonneg.mpr
      (strict_companion_derivative_nonpos a b c d (matrixQuarticLift M x j))) (Finset.mem_univ s)
  unfold matrixQuarticDerivative
  simp_rw [quartic_lift_intertwines M a b c d hchar]
  have hsumn : 0 < -∑ j,strictCompanionDerivative a b c d
      (matrixQuarticLift M x j) (companionStep a b c d (matrixQuarticLift M x j)) := by
    simpa only [Finset.sum_neg_distrib] using hpos.trans_le hle
  exact neg_pos.mp hsumn

/-- The actual average matrix has a strict quadratic energy throughout the
homogeneous d>=1 region. Its characteristic polynomial and all positivity
inequalities come from the preserved coefficient certificate. -/
theorem average_matrix_strict_energy (w z e D u t d : ℝ)
    (hw : 0 < w) (hz : 0 < z) (he : 0 < e) (hD : 0 < D)
    (hu : 0 < u) (ht : 0 < t) (hd : 1 ≤ d) :
    ∀ x : Fin 4 → ℝ,x ≠ 0 →
      0 < matrixQuarticEnergy (averageBlock w z e D u t d)
        (hurwitzC1 w z e D u t d) (hurwitzC2 w z e D u t d)
        (hurwitzC3 w z e D u t d) (hurwitzC4 w z e D u t d) x ∧
      matrixQuarticDerivative (averageBlock w z e D u t d)
        (hurwitzC1 w z e D u t d) (hurwitzC2 w z e D u t d)
        (hurwitzC3 w z e D u t d) (hurwitzC4 w z e D u t d)
        x ((averageBlock w z e D u t d).mulVec x) < 0 := by
  obtain ⟨_,h1,h2,h3,h4,_,hΔ⟩ :=
    homogeneous_hurwitz_certificate w z e D u t d hw hz he hD hu ht hd
  intro x hx
  exact ⟨matrix_quartic_positive _ _ _ _ _ h1 h3 h4 hΔ x hx,
    matrix_quartic_negative _ _ _ _ _ (average_charpoly_polynomial w z e D u t d)
      h4 hΔ x hx⟩

end SharedResourceDynamics
