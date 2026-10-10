module
public import proofs.SharedResourceRealizations.HomogeneousHurwitz
public import proofs.SharedResourceDynamics.QuarticHurwitz

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations Polynomial

theorem real_matrix_scalar {S : Type*} [DecidableEq S] [Fintype S] (r : ℝ) :
    Matrix.scalar S r=r • (1 : Matrix S S ℝ) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.scalar]
  · simp [Matrix.scalar,h]

/-- Polynomial equality is first established over the reals and then mapped
to the complex numbers; no extension from real evaluations is assumed. -/
theorem average_charpoly_polynomial (w z e D u t d : ℝ) :
    (averageBlock w z e D u t d).charpoly=
      X^4+C (hurwitzC1 w z e D u t d)*X^3+
      C (hurwitzC2 w z e D u t d)*X^2+
      C (hurwitzC3 w z e D u t d)*X+C (hurwitzC4 w z e D u t d) := by
  apply Polynomial.funext
  intro r
  rw [Matrix.eval_charpoly,real_matrix_scalar]
  simpa [Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow] using averageBlock_charpoly w z e D u t d r

theorem average_complex_charpoly (w z e D u t d : ℝ) (root : ℂ) :
    ((averageBlock w z e D u t d).map Complex.ofRealHom).charpoly.eval root=
      root^4+(hurwitzC1 w z e D u t d:ℂ)*root^3+
      (hurwitzC2 w z e D u t d:ℂ)*root^2+
      (hurwitzC3 w z e D u t d:ℂ)*root+(hurwitzC4 w z e D u t d:ℂ) := by
  rw [Matrix.charpoly_map,average_charpoly_polynomial]
  simp

theorem average_block_roots_negative_real (w z e D u t d : ℝ)
    (hw : 0 < w) (hz : 0 < z) (he : 0 < e) (hD : 0 < D)
    (hu : 0 < u) (ht : 0 < t) (hd : 1 ≤ d) (root : ℂ)
    (hroot : ((averageBlock w z e D u t d).map Complex.ofRealHom).charpoly.eval root=0) :
    root.re < 0 := by
  obtain ⟨_,h1,h2,h3,h4,_,hΔ⟩ :=
    homogeneous_hurwitz_certificate w z e D u t d hw hz he hD hu ht hd
  apply quartic_roots_negative_real _ _ _ _ h1 h2 h3 h4 hΔ root
  rwa [average_complex_charpoly] at hroot

end SharedResourceDynamics
