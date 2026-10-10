module
public import proofs.SharedResourceDynamics.NaturalNetwork
public import proofs.SharedResourceDynamics.CoordinateJacobian
public import proofs.SharedResourceRealizations.WeakLiteral

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations EndotacticPermanence OAI.Problem326

abbrev SpeciesCount (I : Type*) [Fintype I] := Fintype.card (Species I)

noncomputable def speciesIndex (I : Type*) [Fintype I] :
    Species I ≃ Fin (SpeciesCount I) := Fintype.equivFin (Species I)

noncomputable def indexedCoordinates {I : Type*} [Fintype I] (x : State I) :
    Fin (SpeciesCount I) → ℝ := fun i => coordinates x ((speciesIndex I).symm i)

noncomputable def indexedState {I : Type*} [Fintype I]
    (x : Fin (SpeciesCount I) → ℝ) : State I :=
  fromCoordinates (fun s => x (speciesIndex I s))

noncomputable def indexedField {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : Fin (SpeciesCount I) → ℝ) : Fin (SpeciesCount I) → ℝ :=
  fun i => sourceDerivative p (indexedState x) ((speciesIndex I).symm i)

noncomputable def indexedExponents {I : Type*} [Fintype I] [DecidableEq I]
    (c : Complex I) (i : Fin (SpeciesCount I)) : ℕ :=
  exponents c ((speciesIndex I).symm i)

theorem indexed_coordinates_state {I : Type*} [Fintype I]
    (x : Fin (SpeciesCount I) → ℝ) : indexedCoordinates (indexedState x)=x := by
  funext i
  simp [indexedCoordinates,indexedState,coordinates_fromCoordinates]

theorem indexed_state_coordinates {I : Type*} [Fintype I] (x : State I) :
    indexedState (indexedCoordinates x)=x := by
  cases x
  simp [indexedState,indexedCoordinates,fromCoordinates,coordinates]

theorem coordinates_positive_iff {I : Type*} (x : State I) :
    (∀ s,0 < coordinates x s) ↔ x.Positive := by
  constructor
  · intro h
    exact ⟨fun i => ⟨h (.inl (i,0)),h (.inl (i,1))⟩,
      h (.inr 0),h (.inr 1)⟩
  · intro h s
    rcases s with ⟨i,k⟩ | k <;> fin_cases k
    · exact (h.1 i).1
    · exact (h.1 i).2
    · exact h.2.1
    · exact h.2.2

theorem indexed_positive_iff {I : Type*} [Fintype I] (x : State I) :
    PositiveState (indexedCoordinates x) ↔ x.Positive := by
  rw [← coordinates_positive_iff]
  constructor
  · intro h s
    simpa [indexedCoordinates] using h (speciesIndex I s)
  · intro h i
    exact h ((speciesIndex I).symm i)

def unitComplex {I : Type*} : Species I → Complex I
  | .inl (i,k) => (![.inl (i,0),.inl (i,1)] : Fin 2 → Complex I) k
  | .inr k => (![.inr 1,.inr 2] : Fin 2 → Complex I) k

theorem zero_complex_exponents {I : Type*} [DecidableEq I] (s : Species I) :
    exponents (.inr 0 : Complex I) s=0 := by
  rcases s with ⟨i,k⟩ | k <;> fin_cases k <;>
    simp [exponents,sharedExponents]

theorem unit_complex_exponents {I : Type*} [DecidableEq I]
    (s t : Species I) : exponents (unitComplex s) t=if s=t then 1 else 0 := by
  rcases s with ⟨i,k⟩ | k <;> rcases t with ⟨j,l⟩ | l <;>
    fin_cases k <;> fin_cases l <;>
    simp [unitComplex,exponents,privateExponents,privateZ,sharedExponents]

theorem indexed_zero_complex {I : Type*} [Fintype I] [DecidableEq I] :
    (fun i => (indexedExponents (.inr 0 : Complex I) i:ℝ))=0 := by
  funext i
  simp [indexedExponents,zero_complex_exponents]

theorem indexed_unit_complex {I : Type*} [Fintype I] [DecidableEq I]
    (i : Fin (SpeciesCount I)) :
    (fun j => (indexedExponents (unitComplex ((speciesIndex I).symm i)) j:ℝ))=
      Pi.single i 1 := by
  classical
  funext j
  simp [indexedExponents,unit_complex_exponents,Pi.single_apply,
    (speciesIndex I).symm.injective.eq_iff,eq_comm]

theorem shared_network_full_span {I : Type*} [Fintype I] [DecidableEq I]
    (q : Complex I → Complex I → ℝ) (hq : StronglyConnected q) :
    stoichiometricSubspace (networkSource q indexedExponents)
      (networkTarget q indexedExponents)=⊤ :=
  strongly_connected_network_full_span q indexedExponents hq (.inr 0)
    indexed_zero_complex (fun i => ⟨unitComplex ((speciesIndex I).symm i),
      indexed_unit_complex i⟩)

theorem indexed_activity_monomial {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (c : Complex I) :
    (∏ i,indexedCoordinates x i^indexedExponents c i)=activity x c := by
  rw [activity_monomial]
  exact Fintype.prod_equiv (speciesIndex I).symm _ _ (fun _ => rfl)

theorem indexed_network_eq_auxiliary {I : Type*} [Fintype I] [DecidableEq I]
    (q : Complex I → Complex I → ℝ) (hq : ∀ c t,0 ≤ q c t) (x : State I) :
    indexedMassAction (networkSource q indexedExponents) (networkTarget q indexedExponents)
      (networkRate q) (indexedCoordinates x)=
      (fun i => auxiliaryDerivative q x ((speciesIndex I).symm i)) := by
  funext i
  rw [indexed_network_field q indexedExponents hq]
  simp_rw [indexed_activity_monomial,activity_monomial]
  rfl

/-- The original heterogeneous polynomial field has an ordinary, full-rank
endotactic network on natural complexes at every state. Rates are constants
and the network is independent of the state or initial condition. -/
theorem original_field_endotactic_network {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive) :
    ∃ q : Complex I → Complex I → ℝ,
      (∀ c t,0 ≤ q c t) ∧ StronglyConnected q ∧
      Endotactic (networkSource q indexedExponents) (networkTarget q indexedExponents) ∧
      stoichiometricSubspace (networkSource q indexedExponents)
        (networkTarget q indexedExponents)=⊤ ∧
      (∀ x,indexedMassAction (networkSource q indexedExponents)
        (networkTarget q indexedExponents) (networkRate q) x=indexedField p x) := by
  obtain ⟨q,hq,_,hsc,hfield⟩ := shared_weak_realization p hp
  refine ⟨q,hq,hsc,strongly_connected_network_endotactic q indexedExponents hsc,
    shared_network_full_span q hsc,?_⟩
  intro x
  have h := indexed_network_eq_auxiliary q hq (indexedState x)
  rw [indexed_coordinates_state] at h
  change indexedMassAction (networkSource q indexedExponents)
    (networkTarget q indexedExponents) (networkRate q) x=
      fun i => sourceDerivative p (indexedState x) ((speciesIndex I).symm i)
  simpa only [hfield] using h

end SharedResourceDynamics
