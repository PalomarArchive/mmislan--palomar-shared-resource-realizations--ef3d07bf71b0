module
public import proofs.SharedResourceDynamics.DynamicsDefinitions
public import proofs.SharedResourceDynamics.UniqueEquilibrium

@[expose] public section

namespace SharedResourceSubmission
open SharedResourceRealizations

theorem realization_core {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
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
  exact SharedResourceRealizations.publicationResolution p hp

theorem sharing_threshold {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (∃ x : State I, x.Positive ∧ NaturalRealizableFor x (coefficient (sharingRates I u v))) ↔
      v ≤ (Fintype.card I : ℝ)/8 := by
  exact SharedResourceRealizations.natural_sharing_threshold u v hu hv

theorem sharing_equality_witness : sharingBoundary.Positive ∧
    Stationary (sharingRates (Fin 2) 1 (1/4)) sharingBoundary ∧
    NaturalRealizableFor sharingBoundary (coefficient (sharingRates (Fin 2) 1 (1/4))) ∧
    ∃ l : Complex (Fin 2) → Complex (Fin 2) → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ t,l c t*activity sharingBoundary c=∑ t,l t c*activity sharingBoundary t) ∧
      ∀ y, auxiliaryDerivative l y=sourceDerivative (sharingRates (Fin 2) 1 (1/4)) y := by
  exact ⟨SharedResourceRealizations.sharing_boundary_certificate.1,
    SharedResourceRealizations.sharing_boundary_certificate.2.1,
    SharedResourceRealizations.natural_sharing_boundary,
    SharedResourceRealizations.sharing_boundary_literal⟩

theorem unique_positive_equilibrium {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (hd : 1 ≤ p.d) :
    ∃! x : State I, x.Positive ∧ Stationary p x := by
  exact SharedResourceDynamics.unique_positive_equilibrium p hp hd

end SharedResourceSubmission
