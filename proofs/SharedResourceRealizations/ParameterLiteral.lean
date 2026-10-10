module
public import proofs.SharedResourceRealizations.ParameterCriterion

@[expose] public section

namespace SharedResourceRealizations

theorem shared_parameter_literal_witness {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (he : EndpointTest p) :
    ∃ x : State I, x.Positive ∧ ∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ t, l c t*activity x c=∑ t, l t c*activity x t) ∧
      (∀ y, auxiliaryDerivative l y=sourceDerivative p y) := by
  obtain ⟨x,hx,hr⟩ := (shared_parameter_characterization p hp).mpr he
  obtain ⟨hs,hbud⟩ := (shared_state_characterization p x hp hx).mp hr
  have hc := state_flux_certificate p x hp hx hs (fun i => (hbud i).1) (fun i => (hbud i).2)
  exact ⟨x,hx,(fun c t => flux (stateData p x) c t/activity x c),
    weighted_literal_witness p (activity x) (flux (stateData p x)) (activity_positive x hx) hc⟩

end SharedResourceRealizations
