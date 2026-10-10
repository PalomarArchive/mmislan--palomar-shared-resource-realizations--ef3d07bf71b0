module
public import proofs.SharedResourceDynamics.MatrixQuarticEnergy

@[expose] public section

namespace SharedResourceDynamics
open Polynomial

theorem continuous_matrix_lift {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (s : S) : Continuous (fun x => matrixQuarticLift M x s) := by
  unfold matrixQuarticLift Matrix.mulVec dotProduct
  fun_prop

theorem matrix_lift_smul {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (r : ℝ) (x : S → ℝ) (s : S) :
    matrixQuarticLift M (r • x) s=r • matrixQuarticLift M x s := by
  funext k
  fin_cases k <;> simp [matrixQuarticLift,Matrix.mulVec_smul]

theorem continuous_matrix_energy {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) : Continuous (matrixQuarticEnergy M a b c d) :=
  continuous_finsetSum _ (fun s _ => (continuous_strict_companion a b c d).comp
    (continuous_matrix_lift M s))

theorem matrix_energy_smul {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d r : ℝ) (x : S → ℝ) :
    matrixQuarticEnergy M a b c d (r • x)=r^2*matrixQuarticEnergy M a b c d x := by
  unfold matrixQuarticEnergy
  simp_rw [matrix_lift_smul,strict_companion_smul]
  exact (Finset.mul_sum _ _ _).symm

theorem continuous_matrix_dissipation {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ)
    (hchar : M.charpoly=X^4+C a*X^3+C b*X^2+C c*X+C d) :
    Continuous (fun x => matrixQuarticDerivative M a b c d x (M.mulVec x)) := by
  unfold matrixQuarticDerivative
  simp_rw [quartic_lift_intertwines M a b c d hchar]
  exact continuous_finsetSum _ (fun s _ => (continuous_strict_dissipation a b c d).comp
    (continuous_matrix_lift M s))

theorem matrix_dissipation_smul {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ)
    (hchar : M.charpoly=X^4+C a*X^3+C b*X^2+C c*X+C d) (r : ℝ) (x : S → ℝ) :
    matrixQuarticDerivative M a b c d (r • x) (M.mulVec (r • x))=
      r^2*matrixQuarticDerivative M a b c d x (M.mulVec x) := by
  unfold matrixQuarticDerivative
  simp_rw [quartic_lift_intertwines M a b c d hchar,matrix_lift_smul,strict_dissipation_smul]
  exact (Finset.mul_sum _ _ _).symm

theorem matrix_quartic_norm_bounds {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : Matrix S S ℝ) (a b c d : ℝ)
    (hchar : M.charpoly=X^4+C a*X^3+C b*X^2+C c*X+C d)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d) :
    ∃ m N q : ℝ,0 < m ∧ 0 < N ∧ 0 < q ∧ ∀ x : S → ℝ,
      m*‖x‖^2 ≤ matrixQuarticEnergy M a b c d x ∧
      matrixQuarticEnergy M a b c d x ≤ N*‖x‖^2 ∧
      matrixQuarticDerivative M a b c d x (M.mulVec x) ≤ -q*‖x‖^2 := by
  obtain ⟨m,N,hm,hN,hbounds⟩ := positive_quadratic_bounds (matrixQuarticEnergy M a b c d)
    (continuous_matrix_energy M a b c d) (matrix_energy_smul M a b c d)
    (matrix_quartic_positive M a b c d ha hc hd hΔ)
  obtain ⟨q,hq,hdecay⟩ := negative_quadratic_bound
    (fun x => matrixQuarticDerivative M a b c d x (M.mulVec x))
    (continuous_matrix_dissipation M a b c d hchar) (matrix_dissipation_smul M a b c d hchar)
    (matrix_quartic_negative M a b c d hchar hd hΔ)
  exact ⟨m,N,q,hm,hN,hq,fun x => ⟨(hbounds x).1,(hbounds x).2,hdecay x⟩⟩

theorem hasDerivWithinAt_matrix_mulVec {S : Type*} [Fintype S]
    (M : Matrix S S ℝ) {U : Set ℝ} {t : ℝ} {x : ℝ → (S → ℝ)} {v : S → ℝ}
    (hx : HasDerivWithinAt x v U t) :
    HasDerivWithinAt (fun s => M.mulVec (x s)) (M.mulVec v) U t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  exact HasDerivWithinAt.fun_sum (fun j _ =>
    (hasDerivWithinAt_pi.mp hx j).const_mul (M i j))

theorem hasDerivWithinAt_matrix_lift {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (s : S) {U : Set ℝ} {t : ℝ}
    {x : ℝ → (S → ℝ)} {v : S → ℝ} (hx : HasDerivWithinAt x v U t) :
    HasDerivWithinAt (fun u => matrixQuarticLift M (x u) s) (matrixQuarticLift M v s) U t := by
  apply hasDerivWithinAt_pi.mpr
  intro k
  fin_cases k
  · simpa [matrixQuarticLift] using hasDerivWithinAt_pi.mp hx s
  · simpa [matrixQuarticLift] using hasDerivWithinAt_pi.mp (hasDerivWithinAt_matrix_mulVec M hx) s
  · simpa [matrixQuarticLift] using hasDerivWithinAt_pi.mp (hasDerivWithinAt_matrix_mulVec (M^2) hx) s
  · simpa [matrixQuarticLift] using hasDerivWithinAt_pi.mp (hasDerivWithinAt_matrix_mulVec (M^3) hx) s

/-- The displayed algebraic derivative is the derivative of the energy
along actual differentiable trajectories, including one-sided endpoints. -/
theorem hasDerivWithinAt_matrix_energy {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b c d : ℝ) {U : Set ℝ} {t : ℝ}
    {x : ℝ → (S → ℝ)} {v : S → ℝ} (hx : HasDerivWithinAt x v U t) :
    HasDerivWithinAt (fun s => matrixQuarticEnergy M a b c d (x s))
      (matrixQuarticDerivative M a b c d (x t) v) U t :=
  HasDerivWithinAt.fun_sum (fun s _ => hasDerivWithinAt_strict_companion a b c d
    (hasDerivWithinAt_matrix_lift M s hx))

end SharedResourceDynamics
