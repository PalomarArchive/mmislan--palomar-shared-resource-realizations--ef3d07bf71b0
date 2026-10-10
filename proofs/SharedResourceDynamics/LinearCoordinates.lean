module
public import proofs.SharedResourceDynamics.MeanCoordinates

@[expose] public section

namespace SharedResourceDynamics

theorem moduleMean_add {I : Type*} [Fintype I] (x y : I → ℝ) :
    moduleMean (x+y)=moduleMean x+moduleMean y := by
  simp [moduleMean,Finset.sum_add_distrib,add_div]

theorem moduleMean_smul {I : Type*} [Fintype I] (c : ℝ) (x : I → ℝ) :
    moduleMean (c • x)=c*moduleMean x := by
  simp [moduleMean,← Finset.mul_sum,mul_div_assoc]

/-- The average/deviation bijection is linear, so it transfers both the
Jacobian and quadratic energies. Its codomain keeps the zero-sum constraints. -/
noncomputable def averageLinearEquiv {I : Type*} [Fintype I] [Nonempty I]
    (B : ℝ) (hB : B ≠ 0) : RawVector I ≃ₗ[ℝ] BlockVector I where
  __ := averageEquiv B hB
  map_add' h k := by
    ext i <;>
      simp [averageEquiv,scaledAverage,moduleMean,Finset.sum_add_distrib,add_div] <;>
      ring
  map_smul' c h := by
    ext i <;>
      simp [averageEquiv,scaledAverage,moduleMean,smul_eq_mul,← Finset.mul_sum,
        mul_div_assoc] <;> ring

abbrev FreeIndex {I : Type*} (i0 : I) := {i : I // i ≠ i0}

theorem sum_without_index {I : Type*} [Fintype I] [DecidableEq I]
    (i0 : I) (v : I → ℝ) :
    (∑ i,v i)=v i0+∑ j : FreeIndex i0,v j.val := by
  exact Fintype.sum_eq_add_sum_subtype_ne v i0

noncomputable def restoreZeroSum {I : Type*} [Fintype I] [DecidableEq I]
    (i0 : I) (v : FreeIndex i0 → ℝ) : zeroSumSpace I :=
  ⟨fun i => if h : i=i0 then -(∑ j,v j) else v ⟨i,h⟩,by
    change (∑ i,if h : i=i0 then -(∑ j,v j) else v ⟨i,h⟩)=0
    rw [sum_without_index i0]
    have hne (j : FreeIndex i0) : j.val ≠ i0 := j.property
    simp [hne]⟩

/-- A zero-sum vector has precisely one fewer independent coordinate. -/
noncomputable def zeroSumLinearEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (i0 : I) : zeroSumSpace I ≃ₗ[ℝ] (FreeIndex i0 → ℝ) where
  toFun v j := v j.val
  invFun := restoreZeroSum i0
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i=i0
    · subst i
      have hv := v.property
      change (∑ j,v j)=0 at hv
      rw [sum_without_index i0] at hv
      simp only [restoreZeroSum]
      change -(∑ j : FreeIndex i0,v j.val)=v i0
      linarith
    · simp [restoreZeroSum,hi]
  right_inv v := by
    funext j
    simp [restoreZeroSum,j.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SharedResourceDynamics
