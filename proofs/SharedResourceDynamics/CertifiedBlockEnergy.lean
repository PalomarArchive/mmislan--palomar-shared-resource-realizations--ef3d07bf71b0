module
public import proofs.SharedResourceDynamics.PhysicalBlockEnergy

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

/-! Strict block energy using the actual quartic coefficients. This internal
bridge permits equilibria outside d>=1; endpoint applications prove each
coefficient inequality from the original parameters. -/

theorem certified_average_energy (w z e D u t d : ℝ)
    (h1 : 0 < hurwitzC1 w z e D u t d) (h3 : 0 < hurwitzC3 w z e D u t d)
    (h4 : 0 < hurwitzC4 w z e D u t d)
    (hdelta : 0 < hurwitzC1 w z e D u t d*hurwitzC2 w z e D u t d*
      hurwitzC3 w z e D u t d-(hurwitzC3 w z e D u t d)^2-
      (hurwitzC1 w z e D u t d)^2*hurwitzC4 w z e D u t d)
    (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < averageEnergy w z e D u t d x ∧
      averageEnergyDerivative w z e D u t d x ((averageBlock w z e D u t d).mulVec x) < 0 :=
  ⟨matrix_quartic_positive _ _ _ _ _ h1 h3 h4 hdelta x hx,
    matrix_quartic_negative _ _ _ _ _ (average_charpoly_polynomial w z e D u t d)
      h4 hdelta x hx⟩

/-- Assemble any strict average energy with the actual transverse energies.
The constrained zero-sum coordinates also cover the one-module case. -/
theorem strict_block_energy_of_average {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (hw : 0 < w) (hz : 0 < z) (he : 0 < e)
    (haverage : ∀ x : Fin 4 → ℝ,x ≠ 0 →
      0 < averageEnergy w z e D u t d x ∧
      averageEnergyDerivative w z e D u t d x
        ((averageBlock w z e D u t d).mulVec x) < 0)
    (h : BlockVector I) (hh : h ≠ 0) :
    0 < blockEnergy w z e D u t d h ∧
      blockEnergyDerivative w z e D u t d h (blockAction w z e D u t d h) < 0 := by
  classical
  let DA := fun x : Fin 4 → ℝ => averageEnergyDerivative w z e D u t d x
    ((averageBlock w z e D u t d).mulVec x)
  let DT := fun x : Fin 2 → ℝ => transverseEnergyDerivative w z e x
    ((transverseBlock w z e).mulVec x)
  have hAn (x : Fin 4 → ℝ) : 0 ≤ averageEnergy w z e D u t d x := by
    by_cases hx : x=0
    · simp [averageEnergy,hx]
    · exact (haverage x hx).1.le
  have hAd (x : Fin 4 → ℝ) : DA x ≤ 0 := by
    by_cases hx : x=0
    · simp [DA,averageEnergyDerivative,hx]
    · exact (haverage x hx).2.le
  have hTp (x : Fin 2 → ℝ) (hx : x ≠ 0) :
      0 < transverseEnergy w z e x ∧ DT x < 0 :=
    transverse_strict_energy w z e hw hz he x hx
  have hTn (x : Fin 2 → ℝ) : 0 ≤ transverseEnergy w z e x := by
    by_cases hx : x=0
    · simp [transverseEnergy,hx]
    · exact (hTp x hx).1.le
  have hTd (x : Fin 2 → ℝ) : DT x ≤ 0 := by
    by_cases hx : x=0
    · simp [DT,transverseEnergyDerivative,hx]
    · exact (hTp x hx).2.le
  have hid : blockEnergyDerivative w z e D u t d h (blockAction w z e D u t d h)=
      DA (tupleFour h.1)+∑ i,DT (blockTransverse h i) := by
    unfold blockEnergyDerivative
    rw [show (blockAction w z e D u t d h).1=averageTupleAction w z e D u t d h.1 from rfl,
      average_tuple_matrix]
    simp_rw [block_transverse_action]
    rfl
  have hsum : 0 ≤ ∑ i,transverseEnergy w z e (blockTransverse h i) :=
    Finset.sum_nonneg (fun _ _ => hTn _)
  have hsumd : (∑ i,DT (blockTransverse h i)) ≤ 0 :=
    Finset.sum_nonpos (fun _ _ => hTd _)
  obtain hA | ⟨i,hi⟩ := block_nonzero_component h hh
  · refine ⟨add_pos_of_pos_of_nonneg (haverage _ hA).1 hsum,?_⟩
    rw [hid]
    exact add_neg_of_neg_of_nonpos (haverage _ hA).2 hsumd
  · have hle := Finset.single_le_sum
      (f := fun j : I => transverseEnergy w z e (blockTransverse h j))
      (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
      hTn (blockTransverse h j)) (Finset.mem_univ i)
    have hle' := Finset.single_le_sum
      (f := fun j : I => -DT (blockTransverse h j))
      (fun j (_ : j ∈ (Finset.univ : Finset I)) => neg_nonneg.mpr (hTd (blockTransverse h j)))
      (Finset.mem_univ i)
    have hupper : (∑ j,DT (blockTransverse h j)) ≤ DT (blockTransverse h i) := by
      simpa only [Finset.sum_neg_distrib,neg_le_neg_iff] using hle'
    refine ⟨add_pos_of_nonneg_of_pos (hAn _) ((hTp _ hi).1.trans_le hle),?_⟩
    rw [hid]
    exact add_neg_of_nonpos_of_neg (hAd _) (hupper.trans_lt (hTp _ hi).2)

/-- Pull the constructed block energy back to the original species. -/
noncomputable def certifiedPhysicalEnergy {I : Type*} [Fintype I] [Nonempty I]
    (a b e u v d A B z H : ℝ) (he : 0 < e) (hA : 0 < A) (hB : 0 < B) (hz : 0 < z)
    (haverage : ∀ x : Fin 4 → ℝ,x ≠ 0 →
      0 < averageEnergy (2*e*A) z e ((Fintype.card I:ℝ)*B) u (v*z) d x ∧
      averageEnergyDerivative (2*e*A) z e ((Fintype.card I:ℝ)*B) u (v*z) d x
        ((averageBlock (2*e*A) z e ((Fintype.card I:ℝ)*B) u (v*z) d).mulVec x) < 0) :
    StrictBilinearEnergy (Species I → ℝ)
      (jacobianCLM (SharedResourceSubmission.homogeneousRates I a b e u v d)
        (coordinates (homogeneousState I A B z H))) where
  form := physicalEnergyForm e u v d A B z hB.ne'
  symmetric x y := block_derivative_symm _ _ _ _ _ _ _ _ _
  positive x hx := by
    have hx' : physicalAverageEquiv B hB.ne' x ≠ 0 := by
      intro h
      apply hx
      apply (physicalAverageEquiv B hB.ne').injective
      simpa using h
    have hp := (strict_block_energy_of_average (2*e*A) z e ((Fintype.card I:ℝ)*B)
      u (v*z) d (by positivity) hz he haverage _ hx').1
    change 0 < physicalEnergyDerivative e u v d A B z hB.ne' x x
    rw [physicalEnergyDerivative,block_derivative_diagonal]
    linarith
  negative x hx := by
    have hx' : physicalAverageEquiv B hB.ne' x ≠ 0 := by
      intro h
      apply hx
      apply (physicalAverageEquiv B hB.ne').injective
      simpa using h
    change physicalEnergyDerivative e u v d A B z hB.ne' x
      (jacobianCLM (SharedResourceSubmission.homogeneousRates I a b e u v d)
        (coordinates (homogeneousState I A B z H)) x) < 0
    unfold physicalEnergyDerivative
    rw [physical_jacobian_intertwines]
    exact (strict_block_energy_of_average _ _ _ _ _ _ _ (by positivity)
      hz he haverage _ hx').2

end SharedResourceDynamics
