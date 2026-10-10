module
public import proofs.SharedResourceDynamics.EnergyZeros
public import proofs.SharedResourceDynamics.HomogeneousJacobian

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

noncomputable def averageEnergy (w z e D u t d : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  matrixQuarticEnergy (averageBlock w z e D u t d)
    (hurwitzC1 w z e D u t d) (hurwitzC2 w z e D u t d)
    (hurwitzC3 w z e D u t d) (hurwitzC4 w z e D u t d) x

noncomputable def averageEnergyDerivative (w z e D u t d : ℝ) (x v : Fin 4 → ℝ) : ℝ :=
  matrixQuarticDerivative (averageBlock w z e D u t d)
    (hurwitzC1 w z e D u t d) (hurwitzC2 w z e D u t d)
    (hurwitzC3 w z e D u t d) (hurwitzC4 w z e D u t d) x v

noncomputable def transverseEnergy (w z e : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  matrixSecondEnergy (transverseBlock w z e) ((1+w)*(z+2)) x

noncomputable def transverseEnergyDerivative (w z e : ℝ) (x v : Fin 2 → ℝ) : ℝ :=
  matrixSecondDerivative (transverseBlock w z e) ((1+w)*(z+2)) x v

def blockTransverse {I : Type*} [Fintype I] (h : BlockVector I) (i : I) : Fin 2 → ℝ :=
  ![h.2.1 i,h.2.2 i]

noncomputable def blockAction {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (h : BlockVector I) : BlockVector I :=
  ⟨averageTupleAction w z e D u t d h.1,
    transverseA w z e h.2.1 h.2.2,transverseB w z e h.2.1 h.2.2⟩

theorem block_transverse_action {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (h : BlockVector I) (i : I) :
    blockTransverse (blockAction w z e D u t d h) i=
      (transverseBlock w z e).mulVec (blockTransverse h i) := by
  funext k
  fin_cases k <;> simp [blockTransverse,blockAction,transverseA,transverseB,
    transverseBlock,Matrix.mulVec]
  ring

noncomputable def blockEnergy {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (h : BlockVector I) : ℝ :=
  averageEnergy w z e D u t d (tupleFour h.1)+∑ i,transverseEnergy w z e (blockTransverse h i)

noncomputable def blockEnergyDerivative {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (h k : BlockVector I) : ℝ :=
  averageEnergyDerivative w z e D u t d (tupleFour h.1) (tupleFour k.1)+
    ∑ i,transverseEnergyDerivative w z e (blockTransverse h i) (blockTransverse k i)

/-- All zero-sum coordinates are constrained. When I has one element,
both zero-sum spaces vanish; no artificial transverse state is added. -/
theorem block_nonzero_component {I : Type*} [Fintype I]
    (h : BlockVector I) (hh : h ≠ 0) :
    tupleFour h.1 ≠ 0 ∨ ∃ i,blockTransverse h i ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hh
  apply Prod.ext
  · apply Prod.ext
    · simpa [tupleFour] using congrFun hn.1 0
    · apply Prod.ext
      · simpa [tupleFour] using congrFun hn.1 1
      · apply Prod.ext
        · simpa [tupleFour] using congrFun hn.1 2
        · simpa [tupleFour] using congrFun hn.1 3
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      simpa [blockTransverse] using congrFun (hn.2 i) 0
    · apply Subtype.ext
      funext i
      simpa [blockTransverse] using congrFun (hn.2 i) 1

theorem block_energy_positive {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (hw : 0 < w) (hz : 0 < z) (he : 0 < e)
    (hD : 0 < D) (hu : 0 < u) (ht : 0 < t) (hd : 1 ≤ d)
    (h : BlockVector I) (hh : h ≠ 0) : 0 < blockEnergy w z e D u t d h := by
  classical
  have hAp (x : Fin 4 → ℝ) (hx : x ≠ 0) : 0 < averageEnergy w z e D u t d x :=
    (average_matrix_strict_energy w z e D u t d hw hz he hD hu ht hd x hx).1
  have hAn (x : Fin 4 → ℝ) : 0 ≤ averageEnergy w z e D u t d x := by
    by_cases hx : x=0
    · simp [averageEnergy,hx]
    · exact (hAp x hx).le
  have hTp (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < transverseEnergy w z e x :=
    (transverse_strict_energy w z e hw hz he x hx).1
  have hTn (x : Fin 2 → ℝ) : 0 ≤ transverseEnergy w z e x := by
    by_cases hx : x=0
    · simp [transverseEnergy,hx]
    · exact (hTp x hx).le
  have hsum : 0 ≤ ∑ i,transverseEnergy w z e (blockTransverse h i) :=
    Finset.sum_nonneg (fun _ _ => hTn _)
  obtain hA | ⟨i,hi⟩ := block_nonzero_component h hh
  · exact add_pos_of_pos_of_nonneg (hAp _ hA) hsum
  · have hle := Finset.single_le_sum
      (f := fun j : I => transverseEnergy w z e (blockTransverse h j))
      (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
      hTn (blockTransverse h j)) (Finset.mem_univ i)
    exact add_pos_of_nonneg_of_pos (hAn _) ((hTp _ hi).trans_le hle)

theorem block_energy_negative {I : Type*} [Fintype I]
    (w z e D u t d : ℝ) (hw : 0 < w) (hz : 0 < z) (he : 0 < e)
    (hD : 0 < D) (hu : 0 < u) (ht : 0 < t) (hd : 1 ≤ d)
    (h : BlockVector I) (hh : h ≠ 0) :
    blockEnergyDerivative w z e D u t d h (blockAction w z e D u t d h) < 0 := by
  classical
  let DA := fun x : Fin 4 → ℝ => averageEnergyDerivative w z e D u t d x
    ((averageBlock w z e D u t d).mulVec x)
  let DT := fun x : Fin 2 → ℝ => transverseEnergyDerivative w z e x
    ((transverseBlock w z e).mulVec x)
  have hAp (x : Fin 4 → ℝ) (hx : x ≠ 0) : DA x < 0 :=
    (average_matrix_strict_energy w z e D u t d hw hz he hD hu ht hd x hx).2
  have hAn (x : Fin 4 → ℝ) : DA x ≤ 0 := by
    by_cases hx : x=0
    · simp [DA,averageEnergyDerivative,hx]
    · exact (hAp x hx).le
  have hTp (x : Fin 2 → ℝ) (hx : x ≠ 0) : DT x < 0 :=
    (transverse_strict_energy w z e hw hz he x hx).2
  have hTn (x : Fin 2 → ℝ) : DT x ≤ 0 := by
    by_cases hx : x=0
    · simp [DT,transverseEnergyDerivative,hx]
    · exact (hTp x hx).le
  have hsum : (∑ i,DT (blockTransverse h i)) ≤ 0 :=
    Finset.sum_nonpos (fun _ _ => hTn _)
  have hid : blockEnergyDerivative w z e D u t d h (blockAction w z e D u t d h)=
      DA (tupleFour h.1)+∑ i,DT (blockTransverse h i) := by
    unfold blockEnergyDerivative
    rw [show (blockAction w z e D u t d h).1=averageTupleAction w z e D u t d h.1 from rfl,
      average_tuple_matrix]
    simp_rw [block_transverse_action]
    rfl
  rw [hid]
  obtain hA | ⟨i,hi⟩ := block_nonzero_component h hh
  · exact add_neg_of_neg_of_nonpos (hAp _ hA) hsum
  · have hle := Finset.single_le_sum
      (f := fun j : I => -DT (blockTransverse h j))
      (fun j (_ : j ∈ (Finset.univ : Finset I)) => neg_nonneg.mpr (hTn (blockTransverse h j)))
      (Finset.mem_univ i)
    have hs : (∑ j,DT (blockTransverse h j)) ≤ DT (blockTransverse h i) := by
      simpa only [Finset.sum_neg_distrib,neg_le_neg_iff] using hle
    exact add_neg_of_nonpos_of_neg (hAn _) (hs.trans_lt (hTp _ hi))

end SharedResourceDynamics
