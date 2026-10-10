module
public import proofs.SharedResourceDynamics.QuadraticBounds

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations
open scoped Topology

def fromCoordinates {I : Type*} (x : Species I → ℝ) : State I :=
  ⟨fun i => x (.inl (i,0)),fun i => x (.inl (i,1)),x (.inr 0),x (.inr 1)⟩

theorem coordinates_fromCoordinates {I : Type*} (x : Species I → ℝ) :
    coordinates (fromCoordinates x)=x := by
  funext s
  rcases s with ⟨i,k⟩ | k <;> fin_cases k <;> rfl

noncomputable def coordinateField {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : Species I → ℝ) : Species I → ℝ :=
  sourceDerivative p (fromCoordinates x)

noncomputable def remainderVector {I : Type*} [Fintype I]
    (p : Rates I) (h : Species I → ℝ) : Species I → ℝ :=
  coordinates (quadraticRemainder p (fromCoordinates h))

noncomputable def jacobianLinearMap {I : Type*} [Fintype I] (p : Rates I)
    (x : Species I → ℝ) : (Species I → ℝ) →ₗ[ℝ] (Species I → ℝ) where
  toFun h := coordinates (jacobianAction p (fromCoordinates x) (fromCoordinates h))
  map_add' h k := by
    funext s
    rcases s with ⟨i,j⟩ | j <;> fin_cases j <;>
      simp [coordinates,fromCoordinates,jacobianAction,add_mul,mul_add,
        Finset.sum_add_distrib,Finset.sum_sub_distrib] <;> ring
  map_smul' c h := by
    funext s
    rcases s with ⟨i,j⟩ | j <;> fin_cases j <;>
      simp [coordinates,fromCoordinates,jacobianAction,mul_add,mul_sub,
        ← Finset.mul_sum] <;> ring

noncomputable def jacobianCLM {I : Type*} [Fintype I] (p : Rates I)
    (x : Species I → ℝ) : (Species I → ℝ) →L[ℝ] (Species I → ℝ) :=
  LinearMap.toContinuousLinearMap (jacobianLinearMap p x)

theorem field_vector_taylor {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x h : Species I → ℝ) :
    coordinateField p (x+h)=coordinateField p x+jacobianCLM p x h+remainderVector p h := by
  have ht := field_taylor_exact p (fromCoordinates x) (fromCoordinates h)
  funext s
  rcases s with ⟨i,j⟩ | j
  · fin_cases j
    · simpa [coordinateField,literal_source_adapter,coordinates,fromCoordinates,
        jacobianCLM,jacobianLinearMap,perturbState,remainderVector] using ht.1 i
    · simpa [coordinateField,literal_source_adapter,coordinates,fromCoordinates,
        jacobianCLM,jacobianLinearMap,perturbState,remainderVector] using ht.2.1 i
  · fin_cases j
    · simpa [coordinateField,literal_source_adapter,coordinates,fromCoordinates,
        jacobianCLM,jacobianLinearMap,perturbState,remainderVector] using ht.2.2.1
    · simpa [coordinateField,literal_source_adapter,coordinates,fromCoordinates,
        jacobianCLM,jacobianLinearMap,perturbState,remainderVector] using ht.2.2.2

theorem norm_remainderVector {I : Type*} [Fintype I] (p : Rates I)
    (h : Species I → ℝ) : ‖remainderVector p h‖ ≤ remainderConstant p*‖h‖^2 := by
  have hb (s : Species I) : |h s| ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm h s
  have hs := remainder_component_bounds p (fromCoordinates h) ‖h‖ (norm_nonneg h)
    (fun i => hb (.inl (i,0))) (fun i => hb (.inl (i,1))) (hb (.inr 0))
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (remainderConstant_positive p).le (sq_nonneg ‖h‖))).mpr
  intro s
  rcases s with ⟨i,j⟩ | j
  · fin_cases j
    · simpa [remainderVector,coordinates,Real.norm_eq_abs] using hs.1 i
    · simpa [remainderVector,coordinates,Real.norm_eq_abs] using hs.2.1 i
  · fin_cases j
    · simpa [remainderVector,coordinates,Real.norm_eq_abs] using hs.2.2.1
    · simpa [remainderVector,coordinates,Real.norm_eq_abs] using hs.2.2.2

/-- The linear term is the actual Fréchet derivative of the original
polynomial ODE. The quadratic bound also gives a neighborhood estimate. -/
theorem hasFDerivAt_original_field {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : Species I → ℝ) :
    HasFDerivAt (coordinateField p) (jacobianCLM p x) x := by
  have hC := remainderConstant_positive p
  have hsmall : (remainderVector p) =o[𝓝 0] (fun h : Species I → ℝ => h) := by
    rw [Asymptotics.isLittleO_iff]
    intro eps heps
    have hn : Filter.Tendsto (fun h : Species I → ℝ => ‖h‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      simpa using continuous_norm.tendsto (0 : Species I → ℝ)
    have hnear : ∀ᶠ h : Species I → ℝ in 𝓝 0, ‖h‖ < eps/remainderConstant p :=
      hn.eventually (eventually_lt_nhds (div_pos heps hC))
    filter_upwards [hnear] with h hh
    have hc : ‖h‖*remainderConstant p ≤ eps := (le_div_iff₀ hC).mp hh.le
    have hm := mul_le_mul_of_nonneg_right hc (norm_nonneg h)
    have hr := norm_remainderVector p h
    nlinarith
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  have heq : (fun h : Species I → ℝ =>
      coordinateField p (x+h)-coordinateField p x-jacobianCLM p x h)=remainderVector p := by
    funext h
    rw [field_vector_taylor]
    abel
  simpa only [heq] using hsmall

end SharedResourceDynamics
