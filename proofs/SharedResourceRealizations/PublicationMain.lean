module
public import proofs.SharedResourceRealizations.Main
public import proofs.SharedResourceRealizations.NaturalEndpoint
public import proofs.SharedResourceRealizations.ModuleScaling
public import proofs.SharedResourceRealizations.EntropyQuadratic

@[expose] public section

namespace SharedResourceRealizations

/-- The publication endpoint quantifies over ordinary natural-exponent fields,
arbitrary finite auxiliary complexes, and both directed transfer matrices. -/
theorem publicationResolution {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    (∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧ StronglyConnected l ∧
      (∀ x, auxiliaryDerivative l x=sourceDerivative p x)) ∧
    (∀ x : State I, x.Positive → (NaturalRealizableFor x (coefficient p) ↔
      Stationary p x ∧ ∀ i, 0 ≤ x.A i-x.B i*x.z ∧
        p.e i*(x.B i-x.A i^2) ≤ x.B i)) ∧
    ((∃ x : State I, x.Positive ∧ NaturalRealizableFor x (coefficient p)) ↔ EndpointTest p) ∧
    (EndpointTest p → ∃ x : State I, x.Positive ∧ ∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ t, l c t*activity x c=∑ t, l t c*activity x t) ∧
      (∀ y, auxiliaryDerivative l y=sourceDerivative p y)) ∧
    (∀ sa sb : I → I → ℝ, (∀ i j, 0 ≤ sa i j) → (∀ i j, 0 ≤ sb i j) →
      (∀ i, sa i i=0) → (∀ i, sb i i=0) → ∀ x : State I, x.Positive →
      (NaturalRealizableFor x (abCoefficient p sa sb) ↔
        ABStationary p x (transferFlux sa x) (bTransferFlux sb x) ∧
          ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i)) ∧
    (∀ sa sb : I → I → ℝ, (∀ i j, 0 ≤ sa i j) → (∀ i j, 0 ≤ sb i j) →
      (∀ i, sa i i=0) → (∀ i, sb i i=0) → ∀ x : State I, x.Positive →
      ABStationary p x (transferFlux sa x) (bTransferFlux sb x) →
      (∀ i, 0 ≤ x.A i-x.B i*x.z) → (∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) →
      ∃ l : Complex I → Complex I → ℝ,
        (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
        (∀ c, ∑ t, l c t*activity x c=∑ t, l t c*activity x t) ∧
        (∀ y, auxiliaryDerivative l y=abSourceDerivative p sa sb y)) ∧
    (∀ sa sb : I → I → ℝ, ∀ ell : Species I → ℝ,
      (∀ c, ∑ s, ell s*abCoefficient p sa sb c s=0) → ell=0) := by
  refine ⟨shared_weak_realization p hp,
    (fun x hx => natural_state_characterization p x hp hx),
    natural_parameter_characterization p hp,shared_parameter_literal_witness p hp,
    ?_,?_,fun sa sb ell h => ab_coefficient_annihilator_eq_zero p hp sa sb ell h⟩
  · intro sa sb hsa hsb hda hdb x hx
    exact natural_ab_state_characterization p sa sb x hp hx hsa hsb hda hdb
  · intro sa sb hsa hsb hda hdb x hx hs hK hJ
    exact ab_literal_witness p sa sb x hp hx hsa hsb hda hdb hs hK hJ

theorem natural_sharing_threshold {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (∃ x : State I, x.Positive ∧ NaturalRealizableFor x (coefficient (sharingRates I u v))) ↔
      v ≤ (Fintype.card I : ℝ)/8 := by
  have hp := sharingRates_positive I u v hu hv
  rw [natural_parameter_characterization _ hp,← shared_parameter_characterization _ hp]
  exact sharing_threshold u v hu hv

theorem natural_sharing_boundary :
    NaturalRealizableFor sharingBoundary (coefficient (sharingRates (Fin 2) 1 (1/4))) := by
  have h := sharing_boundary_certificate
  exact (natural_state_characterization _ _
    (sharingRates_positive _ _ _ (by norm_num) (by norm_num)) h.1).mpr h.2

end SharedResourceRealizations
