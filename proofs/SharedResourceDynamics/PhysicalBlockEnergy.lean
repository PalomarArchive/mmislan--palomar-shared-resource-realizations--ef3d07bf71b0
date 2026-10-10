module
public import proofs.SharedResourceDynamics.EnergyBilinearAlgebra
public import proofs.SharedResourceDynamics.BilinearEnergy
public import proofs.SharedResourceDynamics.CoordinateJacobian

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission

def rawCoordinatesLinearEquiv (I : Type*) : (Species I → ℝ) ≃ₗ[ℝ] RawVector I where
  toFun h := ⟨fun i => h (.inl (i,0)),fun i => h (.inl (i,1)),h (.inr 0),h (.inr 1)⟩
  invFun h := coordinates (rawState h)
  left_inv h := by
    funext s
    rcases s with ⟨i,k⟩ | k <;> fin_cases k <;> rfl
  right_inv h := by cases h; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def physicalAverageEquiv {I : Type*} [Fintype I] [Nonempty I]
    (B : ℝ) (hB : B ≠ 0) : (Species I → ℝ) ≃ₗ[ℝ] BlockVector I :=
  (rawCoordinatesLinearEquiv I).trans (averageLinearEquiv B hB)

theorem from_coordinates_state {I : Type*} (x : State I) :
    fromCoordinates (coordinates x)=x := by cases x; rfl

theorem raw_coordinates_state {I : Type*} (h : RawVector I) :
    rawCoordinatesLinearEquiv I (coordinates (rawState h))=h := by cases h; rfl

theorem raw_state_coordinates {I : Type*} (h : Species I → ℝ) :
    rawState (rawCoordinatesLinearEquiv I h)=fromCoordinates h := rfl

theorem physical_jacobian_intertwines {I : Type*} [Fintype I] [Nonempty I]
    (a b e u v d A B z H : ℝ) (hB : B ≠ 0) (h : Species I → ℝ) :
    physicalAverageEquiv B hB
      (jacobianCLM (homogeneousRates I a b e u v d) (coordinates (homogeneousState I A B z H)) h)=
      blockAction (2*e*A) z e ((Fintype.card I:ℝ)*B) u (v*z) d
        (physicalAverageEquiv B hB h) := by
  have hactual := congrArg (fun x : State I => rawCoordinatesLinearEquiv I (coordinates x))
    (actual_homogeneous_jacobian a b e u v d A B z H (rawCoordinatesLinearEquiv I h))
  have hraw : rawCoordinatesLinearEquiv I
      (jacobianCLM (homogeneousRates I a b e u v d) (coordinates (homogeneousState I A B z H)) h)=
      homogeneousRawJacobian e u v d A B z (rawCoordinatesLinearEquiv I h) := by
    simpa [raw_state_coordinates,raw_coordinates_state,jacobianCLM,jacobianLinearMap,
      from_coordinates_state] using hactual
  change averageLinearEquiv B hB
    (rawCoordinatesLinearEquiv I
      (jacobianCLM (homogeneousRates I a b e u v d) (coordinates (homogeneousState I A B z H)) h))=_
  rw [hraw]
  exact average_linear_jacobian e u v d A B z hB (rawCoordinatesLinearEquiv I h)

noncomputable def physicalEnergyDerivative {I : Type*} [Fintype I] [Nonempty I]
    (e u v d A B z : ℝ) (hB : B ≠ 0) (x y : Species I → ℝ) : ℝ :=
  blockEnergyDerivative (2*e*A) z e ((Fintype.card I:ℝ)*B) u (v*z) d
    (physicalAverageEquiv B hB x) (physicalAverageEquiv B hB y)

noncomputable def physicalEnergyForm {I : Type*} [Fintype I] [Nonempty I]
    (e u v d A B z : ℝ) (hB : B ≠ 0) :
    (Species I → ℝ) →L[ℝ] (Species I → ℝ) →L[ℝ] ℝ :=
  finiteBilinearCLM (curriedBilinear (physicalEnergyDerivative e u v d A B z hB)
    (fun x y => block_derivative_symm _ _ _ _ _ _ _ _ _)
    (fun x y k => by
      unfold physicalEnergyDerivative
      rw [map_add]
      exact block_derivative_add_left _ _ _ _ _ _ _ _ _ _)
    (fun r x k => by
      unfold physicalEnergyDerivative
      rw [map_smul]
      exact block_derivative_smul_left _ _ _ _ _ _ _ _ _ _))

/-- The strict energy is constructed for the original ODE's actual
Jacobian, with no caller-supplied spectral or Lyapunov hypotheses. -/
noncomputable def homogeneousPhysicalEnergy {I : Type*} [Fintype I] [Nonempty I]
    (a b e u v d A B z H : ℝ) (he : 0 < e) (hu : 0 < u) (hv : 0 < v)
    (hd : 1 ≤ d) (hA : 0 < A) (hB : 0 < B) (hz : 0 < z) :
    StrictBilinearEnergy (Species I → ℝ)
      (jacobianCLM (homogeneousRates I a b e u v d) (coordinates (homogeneousState I A B z H))) where
  form := physicalEnergyForm e u v d A B z hB.ne'
  symmetric x y := block_derivative_symm _ _ _ _ _ _ _ _ _
  positive x hx := by
    have hcard : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    have hx' : physicalAverageEquiv B hB.ne' x ≠ 0 := by
      intro h
      apply hx
      apply (physicalAverageEquiv B hB.ne').injective
      simpa using h
    have hp := block_energy_positive (2*e*A) z e ((Fintype.card I:ℝ)*B) u (v*z) d
      (by positivity) hz he (mul_pos hcard hB) hu (mul_pos hv hz) hd _ hx'
    change 0 < physicalEnergyDerivative e u v d A B z hB.ne' x x
    rw [physicalEnergyDerivative,block_derivative_diagonal]
    linarith
  negative x hx := by
    have hcard : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    have hx' : physicalAverageEquiv B hB.ne' x ≠ 0 := by
      intro h
      apply hx
      apply (physicalAverageEquiv B hB.ne').injective
      simpa using h
    change physicalEnergyDerivative e u v d A B z hB.ne' x
      (jacobianCLM (homogeneousRates I a b e u v d)
        (coordinates (homogeneousState I A B z H)) x) < 0
    unfold physicalEnergyDerivative
    rw [physical_jacobian_intertwines]
    exact block_energy_negative _ _ _ _ _ _ _ (by positivity) hz he
      (mul_pos hcard hB) hu (mul_pos hv hz) hd _ hx'

end SharedResourceDynamics
