module
public import proofs.SharedResourceDynamics.SharedNetwork
public import proofs.SharedResourceRealizations.ABTransferCriterion

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations EndotacticPermanence OAI.Problem326

theorem edge_matrix_weighted_drift {C E : Type*} [Fintype C] [Fintype E] [DecidableEq C]
    (source target : E → C) (q : E → ℝ) (m y : C → ℝ) :
    (∑ c,∑ t,edgeMatrix source target q c t*m c*(y t-y c))=
      ∑ r,q r*m (source r)*(y (target r)-y (source r)) := by
  calc
    _ = ∑ c,∑ r,∑ t,(if source r=c ∧ target r=t then q r else 0)*m c*(y t-y c) := by
      simp_rw [edgeMatrix,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ r,∑ c,∑ t,(if source r=c ∧ target r=t then q r else 0)*m c*(y t-y c) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have hid (c t : C) :
          (if source r=c ∧ target r=t then q r else 0)*m c*(y t-y c)=
          if c=source r then
            (if t=target r then q r*m (source r)*(y (target r)-y (source r)) else 0)
            else 0 := by
        by_cases hc : c=source r
        · subst c
          by_cases ht : t=target r
          · subst t
            simp
          · simp [ht,Ne.symm ht]
        · simp [hc,Ne.symm hc]
      simp_rw [hid]
      simp

theorem auxiliary_derivative_add {I : Type*} [Fintype I] [DecidableEq I]
    (q r : Complex I → Complex I → ℝ) (x : State I) :
    auxiliaryDerivative (q+r) x=auxiliaryDerivative q x+auxiliaryDerivative r x := by
  funext s
  simp [auxiliaryDerivative,add_mul,Finset.sum_add_distrib]

theorem auxiliary_a_transport {I : Type*} [Fintype I] [DecidableEq I]
    (sa : I → I → ℝ) (x : State I) (s : Species I) :
    auxiliaryDerivative (aTransport sa) x s=
      ∑ ij : I × I,sa ij.1 ij.2*x.A ij.1*
        (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s) := by
  unfold auxiliaryDerivative aTransport
  simp_rw [← activity_monomial]
  change (∑ c,∑ t,edgeMatrix _ _ _ c t*activity x c*(complexes t s-complexes c s))=_
  rw [edge_matrix_weighted_drift]
  simp [activity]

theorem auxiliary_b_transport {I : Type*} [Fintype I] [DecidableEq I]
    (sb : I → I → ℝ) (x : State I) (s : Species I) :
    auxiliaryDerivative (bTransport sb) x s=
      ∑ ij : I × I,sb ij.1 ij.2*x.B ij.1*
        (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s) := by
  unfold auxiliaryDerivative bTransport
  simp_rw [← activity_monomial]
  change (∑ c,∑ t,edgeMatrix _ _ _ c t*activity x c*(complexes t s-complexes c s))=_
  rw [edge_matrix_weighted_drift]
  simp [activity]

theorem augmented_field_literal {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (q : Complex I → Complex I → ℝ)
    (hfield : ∀ x,auxiliaryDerivative q x=sourceDerivative p x) :
    ∀ x,auxiliaryDerivative (q+aTransport sa+bTransport sb) x=abSourceDerivative p sa sb x := by
  intro x
  rw [auxiliary_derivative_add,auxiliary_derivative_add,hfield]
  funext s
  simp only [Pi.add_apply,auxiliary_a_transport,auxiliary_b_transport,
    abSourceDerivative,aSourceDerivative]

/-- Nonnegative directed transfers add edges to the original strongly
connected realization. Literal field equality holds also on the boundary. -/
theorem transported_weak_realization {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ)
    (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j) :
    ∃ q : Complex I → Complex I → ℝ,(∀ c t,0 ≤ q c t) ∧ StronglyConnected q ∧
      ∀ x,auxiliaryDerivative q x=abSourceDerivative p sa sb x := by
  obtain ⟨q,hq,hdiag,hsc,hfield⟩ := shared_weak_realization p hp
  have ha (c t : Complex I) : 0 ≤ aTransport sa c t :=
    edgeMatrix_nonneg _ _ _ (fun ij : I × I => hsa ij.1 ij.2) c t
  have hb (c t : Complex I) : 0 ≤ bTransport sb c t :=
    edgeMatrix_nonneg _ _ _ (fun ij : I × I => hsb ij.1 ij.2) c t
  refine ⟨q+aTransport sa+bTransport sb,
    fun c t => add_nonneg (add_nonneg (hq c t) (ha c t)) (hb c t),?_,
    augmented_field_literal p sa sb q hfield⟩
  intro c t
  apply Relation.ReflTransGen.mono (fun i j hij => ?_) c t (hsc c t)
  change 0 < q i j+aTransport sa i j+bTransport sb i j
  linarith [ha i j,hb i j]

noncomputable def transportedCoordinateField {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : Species I → ℝ) : Species I → ℝ :=
  abSourceDerivative p sa sb (fromCoordinates x)

noncomputable def transportedIndexedField {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : Fin (SpeciesCount I) → ℝ) :
    Fin (SpeciesCount I) → ℝ :=
  fun i => abSourceDerivative p sa sb (indexedState x) ((speciesIndex I).symm i)

theorem transported_field_endotactic_network {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ)
    (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j) :
    ∃ q : Complex I → Complex I → ℝ,(∀ c t,0 ≤ q c t) ∧ StronglyConnected q ∧
      Endotactic (networkSource q indexedExponents) (networkTarget q indexedExponents) ∧
      stoichiometricSubspace (networkSource q indexedExponents)
        (networkTarget q indexedExponents)=⊤ ∧
      ∀ x,indexedMassAction (networkSource q indexedExponents)
        (networkTarget q indexedExponents) (networkRate q) x=transportedIndexedField p sa sb x := by
  obtain ⟨q,hq,hsc,hfield⟩ := transported_weak_realization p hp sa sb hsa hsb
  refine ⟨q,hq,hsc,strongly_connected_network_endotactic q indexedExponents hsc,
    shared_network_full_span q hsc,?_⟩
  intro x
  have h := indexed_network_eq_auxiliary q hq (indexedState x)
  rw [indexed_coordinates_state] at h
  change indexedMassAction (networkSource q indexedExponents)
    (networkTarget q indexedExponents) (networkRate q) x=
      fun i => abSourceDerivative p sa sb (indexedState x) ((speciesIndex I).symm i)
  simpa only [hfield] using h

end SharedResourceDynamics
