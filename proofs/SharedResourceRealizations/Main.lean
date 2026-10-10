module
public import proofs.SharedResourceRealizations.WeakLiteral
public import proofs.SharedResourceRealizations.ParameterLiteral
public import proofs.SharedResourceRealizations.ATransferCriterion
public import proofs.SharedResourceRealizations.Geometry

@[expose] public section

namespace SharedResourceRealizations

/-- The literal uniform family endpoint: WR, unrestricted CB at a state, explicit
parameter elimination, arbitrary directed A-transfer, and the base rank bridge. -/
theorem sharedResourceResolution {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    (∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧ StronglyConnected l ∧
      (∀ x, auxiliaryDerivative l x=sourceDerivative p x)) ∧
    (∀ x : State I, x.Positive → (RealizableAt p x ↔ Stationary p x ∧
      ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i)) ∧
    (DisguisedToric p ↔ EndpointTest p) ∧
    (EndpointTest p → ∃ x : State I, x.Positive ∧ ∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ t, l c t*activity x c=∑ t, l t c*activity x t) ∧
      (∀ y, auxiliaryDerivative l y=sourceDerivative p y)) ∧
    (∀ sigma : I → I → ℝ, (∀ i j, 0 ≤ sigma i j) → (∀ i, sigma i i=0) →
      ∀ x : State I, x.Positive → (ARealizableAt p x (transferFlux sigma x) ↔
        AStationary p x (transferFlux sigma x) ∧
          ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i)) ∧
    (∀ sigma : I → I → ℝ, (∀ i j, 0 ≤ sigma i j) → (∀ i, sigma i i=0) →
      ∀ x : State I, x.Positive → AStationary p x (transferFlux sigma x) →
        (∀ i, 0 ≤ x.A i-x.B i*x.z) → (∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) →
        ∃ l : Complex I → Complex I → ℝ,
          (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
          (∀ c, ∑ t, l c t*activity x c=∑ t, l t c*activity x t) ∧
          (∀ y, auxiliaryDerivative l y=aSourceDerivative p sigma y)) ∧
    (∀ ell : Species I → ℝ, (∀ c, ∑ s, ell s*coefficient p c s=0) → ell=0) := by
  refine ⟨shared_weak_realization p hp,
    (fun x hx => shared_state_characterization p x hp hx),
    shared_parameter_characterization p hp,shared_parameter_literal_witness p hp,?_,?_,
    coefficient_annihilator_eq_zero p hp⟩
  · intro sigma hsi hdiag x hx
    exact a_state_characterization p x (transferFlux sigma x) hp hx
      (fun i j => mul_nonneg (hsi i j) (hx.1 i).1.le)
      (fun i => by simp [transferFlux,hdiag i])
  · intro sigma hsi hdiag x hx hs hK hJ
    exact a_literal_witness p sigma x hp hx hsi hdiag hs hK hJ

end SharedResourceRealizations
