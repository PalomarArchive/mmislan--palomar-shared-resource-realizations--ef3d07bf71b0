module
public import proofs.SharedResourceDynamics.MatrixEnergyCalculus

@[expose] public section

namespace SharedResourceDynamics
open Polynomial SharedResourceRealizations

theorem quadratic_matrix_annihilator {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b : ℝ) (hchar : M.charpoly=X^2+C a*X+C b) :
    M^2+a • M+b • 1=0 := by
  have h := Matrix.aeval_self_charpoly M
  rw [hchar] at h
  simpa only [map_add,map_mul,map_pow,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] using h

noncomputable def matrixSecondEnergy {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) (x : S → ℝ) : ℝ :=
  ∑ s,(b*(x s)^2+(b+1)*(M.mulVec x s)^2+((M^2).mulVec x s)^2)

noncomputable def matrixSecondDerivative {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) (x v : S → ℝ) : ℝ :=
  ∑ s,2*(b*x s*v s+(b+1)*(M.mulVec x s)*(M.mulVec v s)+
    ((M^2).mulVec x s)*((M^2).mulVec v s))

theorem matrix_second_dissipation {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b : ℝ) (hchar : M.charpoly=X^2+C a*X+C b) (x : S → ℝ) :
    matrixSecondDerivative M b x (M.mulVec x)=
      -2*a*(∑ s,((M.mulVec x s)^2+((M^2).mulVec x s)^2)) := by
  have hp := quadratic_matrix_annihilator M a b hchar
  have h2 (v : S → ℝ) (s : S) :
      (M^2).mulVec v s+a*M.mulVec v s+b*v s=0 := by
    have h := congrArg (fun N : Matrix S S ℝ => N.mulVec v s) hp
    simpa [Matrix.add_mulVec,Matrix.smul_mulVec] using h
  unfold matrixSecondDerivative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have h0 := h2 x s
  have h1 := h2 (M.mulVec x) s
  simp only [Matrix.mulVec_mulVec,← pow_two] at h1 ⊢
  linear_combination 2*(M.mulVec x s)*h0+2*((M^2).mulVec x s)*h1

theorem matrix_second_positive {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) (hb : 0 < b) (x : S → ℝ) (hx : x ≠ 0) :
    0 < matrixSecondEnergy M b x := by
  classical
  obtain ⟨s,hs⟩ : ∃ s,x s ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hpos : 0 < b*(x s)^2+(b+1)*(M.mulVec x s)^2+((M^2).mulVec x s)^2 := by
    have := mul_pos hb (sq_pos_of_ne_zero hs)
    positivity
  have hle := Finset.single_le_sum
    (f := fun j : S => b*(x j)^2+(b+1)*(M.mulVec x j)^2+((M^2).mulVec x j)^2)
    (fun j (_ : j ∈ (Finset.univ : Finset S)) =>
      show 0 ≤ b*(x j)^2+(b+1)*(M.mulVec x j)^2+((M^2).mulVec x j)^2 by positivity)
    (Finset.mem_univ s)
  exact hpos.trans_le hle

theorem matrix_second_negative {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a b : ℝ) (hchar : M.charpoly=X^2+C a*X+C b)
    (ha : 0 < a) (hb : 0 < b) (x : S → ℝ) (hx : x ≠ 0) :
    matrixSecondDerivative M b x (M.mulVec x) < 0 := by
  classical
  have hex : ∃ s,M.mulVec x s ≠ 0 ∨ (M^2).mulVec x s ≠ 0 := by
    by_contra h
    push Not at h
    have hp := quadratic_matrix_annihilator M a b hchar
    apply hx
    funext s
    have hv := congrArg (fun N : Matrix S S ℝ => N.mulVec x s) hp
    simp [Matrix.add_mulVec,Matrix.smul_mulVec,(h s).1,(h s).2] at hv
    exact hv.resolve_left hb.ne'
  obtain ⟨s,hs⟩ := hex
  have hpos : 0 < (M.mulVec x s)^2+((M^2).mulVec x s)^2 := by
    rcases hs with hs | hs
    · nlinarith [sq_pos_of_ne_zero hs,sq_nonneg ((M^2).mulVec x s)]
    · nlinarith [sq_nonneg (M.mulVec x s),sq_pos_of_ne_zero hs]
  have hle := Finset.single_le_sum
    (f := fun j : S => (M.mulVec x j)^2+((M^2).mulVec x j)^2)
    (fun j (_ : j ∈ (Finset.univ : Finset S)) =>
    add_nonneg (sq_nonneg (M.mulVec x j)) (sq_nonneg ((M^2).mulVec x j))) (Finset.mem_univ s)
  rw [matrix_second_dissipation M a b hchar]
  have := hpos.trans_le hle
  nlinarith

theorem continuous_matrix_second_energy {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) : Continuous (matrixSecondEnergy M b) := by
  unfold matrixSecondEnergy Matrix.mulVec dotProduct
  fun_prop

theorem matrix_second_smul {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b r : ℝ) (x : S → ℝ) :
    matrixSecondEnergy M b (r • x)=r^2*matrixSecondEnergy M b x := by
  unfold matrixSecondEnergy
  simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem hasDerivWithinAt_matrix_second_energy {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (b : ℝ) {U : Set ℝ} {t : ℝ}
    {x : ℝ → (S → ℝ)} {v : S → ℝ} (hx : HasDerivWithinAt x v U t) :
    HasDerivWithinAt (fun s => matrixSecondEnergy M b (x s))
      (matrixSecondDerivative M b (x t) v) U t := by
  apply HasDerivWithinAt.fun_sum
  intro s _
  have h0 := hasDerivWithinAt_pi.mp hx s
  have h1 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_matrix_mulVec M hx) s
  have h2 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_matrix_mulVec (M^2) hx) s
  have hsum := (((h0.pow 2).const_mul b).add ((h1.pow 2).const_mul (b+1))).add (h2.pow 2)
  convert hsum using 1
  dsimp
  ring

theorem transverse_charpoly_polynomial (w z e : ℝ) :
    (transverseBlock w z e).charpoly=
      X^2+C (2*(1+w)+1+z+e)*X+C ((1+w)*(z+2)) := by
  apply Polynomial.funext
  intro r
  rw [Matrix.eval_charpoly,real_matrix_scalar]
  simpa using transverseBlock_charpoly w z e r

/-- A strict energy for each genuine transverse block. -/
theorem transverse_strict_energy (w z e : ℝ) (hw : 0 < w) (hz : 0 < z) (he : 0 < e)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < matrixSecondEnergy (transverseBlock w z e) ((1+w)*(z+2)) x ∧
      matrixSecondDerivative (transverseBlock w z e) ((1+w)*(z+2))
        x ((transverseBlock w z e).mulVec x) < 0 := by
  have ha : 0 < 2*(1+w)+1+z+e := by positivity
  have hb : 0 < (1+w)*(z+2) := by positivity
  exact ⟨matrix_second_positive _ _ hb x hx,
    matrix_second_negative _ _ _ (transverse_charpoly_polynomial w z e) ha hb x hx⟩

end SharedResourceDynamics
