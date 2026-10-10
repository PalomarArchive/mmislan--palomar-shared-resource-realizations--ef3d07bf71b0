module
public import proofs.SharedResourceRealizations.WeakConnectivity
public import proofs.SharedResourceRealizations.LiteralWitness

@[expose] public section

namespace SharedResourceRealizations

theorem shared_weak_realization {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    ∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧ StronglyConnected l ∧
      (∀ x, auxiliaryDerivative l x=sourceDerivative p x) := by
  let l := fun c t => flux (weakData p) c t/weakActivity p c
  have hw := weighted_literal_witness p (weakActivity p) (flux (weakData p))
    (weakActivity_pos p hp) (weak_flux_certificate p hp)
  refine ⟨l,hw.1,hw.2.1,?_,hw.2.2.2⟩
  intro c t
  exact Relation.ReflTransGen.mono
    (fun a b h => div_pos h (weakActivity_pos p hp a)) c t
    (weak_flux_strongly_connected p hp c t)

end SharedResourceRealizations
