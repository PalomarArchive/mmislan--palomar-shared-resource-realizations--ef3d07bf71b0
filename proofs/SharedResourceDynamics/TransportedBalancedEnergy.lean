module
public import proofs.SharedResourceDynamics.WeightedJacobianEnergy
public import proofs.SharedResourceDynamics.TransportedJacobian
public import proofs.SharedResourceDynamics.SharedEntropy

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

theorem transported_natural_coefficient_field {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) :
    naturalCoefficientField exponents (abCoefficient p sa sb)=transportedCoordinateField p sa sb := by
  funext y
  simpa only [coordinates_fromCoordinates,transportedCoordinateField] using
    transported_as_coefficient_field p sa sb (fromCoordinates y)

/-- Uniqueness of the actual derivative identifies the generic monomial
calculation with the Jacobian computed from the original ODE. -/
theorem transported_jacobian_natural {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (xstar : State I) (hx : xstar.Positive) :
    transportedJacobianCLM p sa sb (coordinates xstar)=
      naturalCoefficientJacobian exponents (abCoefficient p sa sb) (coordinates xstar) := by
  have hn := hasFDerivAt_natural_coefficient_field exponents (abCoefficient p sa sb)
    (coordinates xstar) (coordinates_positive xstar hx)
  rw [transported_natural_coefficient_field p sa sb] at hn
  exact (hasFDerivAt_transported_field p sa sb (coordinates xstar)).unique hn

/-- The ordinary realization hypothesis produces the circulation and hence
the strict energy of the actual transported Jacobian. No spectral or energy
certificate is assumed by the model endpoint. -/
theorem exists_transported_complex_balanced_energy {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ)
    (xstar : State I) (hx : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb)) :
    Nonempty (StrictBilinearEnergy (Species I → ℝ)
      (transportedJacobianCLM p sa sb (coordinates xstar))) := by
  obtain ⟨q,hq⟩ := natural_realizable_balanced_rows xstar hx (abCoefficient p sa sb) hcb
  have hq' : BalancedRows (fun c s => (exponents c s:ℝ))
      (fun c s => naturalMonomial exponents (coordinates xstar) c*abCoefficient p sa sb c s) q := by
    rw [← complexes_eq_exponents]
    simpa only [shared_monomial_activity] using hq
  rw [transported_jacobian_natural p sa sb xstar hx]
  exact ⟨naturalWeightedEnergy exponents (abCoefficient p sa sb) (coordinates xstar)
    (coordinates_positive xstar hx) q hq' (ab_coefficient_annihilator_eq_zero p hp sa sb)⟩

end SharedResourceDynamics
