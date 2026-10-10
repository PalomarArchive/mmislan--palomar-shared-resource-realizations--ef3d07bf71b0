module
public import proofs.SharedResourceDynamics.MiddleChetaevCertificate

@[expose] public section

namespace SharedResourceSubmission
open SharedResourceRealizations SharedResourceDynamics

/-- The exact three equilibria, two actual exponential stability conclusions,
and the actual quantified nonlinear exit at the middle equilibrium. -/
theorem exact_bistability_and_instability : counterexampleRates.Positive ∧
    (∀ x : State (Fin 1), x.Positive →
      (Stationary counterexampleRates x ↔
        x=counterexampleState (3/2) ∨ x=counterexampleState 3 ∨ x=counterexampleState 7)) ∧
    (counterexampleState (3/2)).Positive ∧ (counterexampleState 3).Positive ∧
    (counterexampleState 7).Positive ∧
    LocallyExponentiallyStable counterexampleRates (counterexampleState (3/2)) ∧
    LocallyExponentiallyStable counterexampleRates (counterexampleState 7) ∧
    Unstable counterexampleRates (counterexampleState 3) := by
  obtain ⟨hp,hequilibria,hl,hm,hh,hls,hhs⟩ := example_equilibria_and_outer_stability
  have h : exampleRates.Positive ∧
      (∀ x : State (Fin 1),x.Positive →
        (Stationary exampleRates x ↔
          x=exampleState (3/2) ∨ x=exampleState 3 ∨ x=exampleState 7)) ∧
      (exampleState (3/2)).Positive ∧ (exampleState 3).Positive ∧ (exampleState 7).Positive ∧
      LocallyExponentiallyStable exampleRates (exampleState (3/2)) ∧
      LocallyExponentiallyStable exampleRates (exampleState 7) ∧
      Unstable exampleRates (exampleState 3) :=
    ⟨hp,hequilibria,hl,hm,hh,hls,hhs,example_middle_nonlinear_instability⟩
  simpa only [exampleRates,exampleState,counterexampleRates,counterexampleState] using h

end SharedResourceSubmission
