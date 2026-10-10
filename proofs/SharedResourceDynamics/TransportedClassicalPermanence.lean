module
public import proofs.SharedResourceDynamics.TransportedPermanence
public import proofs.SharedResourceDynamics.ClassicalPermanence

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission EndotacticPermanence OAI.Problem326 Set

theorem continuous_transportedCoordinateField {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) : Continuous (transportedCoordinateField p sa sb) := by
  have hc : Continuous (coordinateField p) :=
    continuous_iff_continuousAt.mpr (fun x => (hasFDerivAt_original_field p x).continuousAt)
  apply continuous_pi
  intro s
  have hs : Continuous (fun y => coordinateField p y s) := (continuous_apply s).comp hc
  change Continuous (fun y => coordinateField p y s+
    (∑ ij : I × I,sa ij.1 ij.2*(fromCoordinates y).A ij.1*
      (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s))+
    (∑ ij : I × I,sb ij.1 ij.2*(fromCoordinates y).B ij.1*
      (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s)))
  unfold fromCoordinates
  fun_prop

theorem continuous_transportedIndexedField {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) : Continuous (transportedIndexedField p sa sb) := by
  change Continuous (fun x => speciesToFin (transportedCoordinateField p sa sb (finToSpecies x)))
  exact continuous_speciesToFin.comp
    ((continuous_transportedCoordinateField p sa sb).comp continuous_finToSpecies)

theorem unique_transported_classical_from_indexed {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x0 : State I)
    (x : ℝ → (Fin (SpeciesCount I) → ℝ))
    (hx : IsCaratheodorySolution (fun _ => transportedIndexedField p sa sb) (indexedCoordinates x0) x)
    (hpos : ∀ t,0 ≤ t → PositiveState (x t))
    (huniq : ∀ y,IsCaratheodorySolution (fun _ => transportedIndexedField p sa sb)
      (indexedCoordinates x0) y → EqOn x y (Ici 0)) :
    TransportedUniqueForwardFrom p sa sb x0 (fun t => indexedState (x t)) := by
  have hreg := autonomous_ac_classical (transportedIndexedField p sa sb)
    (continuous_transportedIndexedField p sa sb) _ x hx
  have hX0 : indexedState (x 0)=x0 := by
    rw [hx.1,indexed_state_coordinates]
  have hforward : TransportedForwardSolution p sa sb (fun t => indexedState (x t)) := by
    refine ⟨?_,?_,?_⟩
    · simpa only [coordinates_indexedState,Function.comp_def] using
        continuous_finToSpecies.comp_continuousOn hreg.1
    · intro t ht
      rw [show (fun s => coordinates (indexedState (x s)))=
        (fun s => finToSpecies (x s)) from funext (fun _ => coordinates_indexedState _)]
      apply hasDerivWithinAt_pi.mpr
      intro s
      simpa only [finToSpecies,transportedIndexedField,Equiv.symm_apply_apply] using
        hasDerivWithinAt_pi.mp (hreg.2 t ht) (speciesIndex I s)
    · intro t ht
      apply (indexed_positive_iff (indexedState (x t))).mp
      rw [indexed_coordinates_state]
      exact hpos t ht
  refine ⟨hX0,hforward,?_⟩
  intro Y hY0 hY t ht
  have hYcont : ContinuousOn (fun t => indexedCoordinates (Y t)) (Ici 0) :=
    continuous_speciesToFin.comp_continuousOn hY.1
  have hYder : ∀ t,0 ≤ t → HasDerivWithinAt (fun s => indexedCoordinates (Y s))
      (transportedIndexedField p sa sb (indexedCoordinates (Y t))) (Ici 0) t := by
    intro t ht
    apply hasDerivWithinAt_pi.mpr
    intro i
    simpa only [indexedCoordinates,transportedIndexedField,indexed_state_coordinates] using
      hasDerivWithinAt_pi.mp (hY.2.1 t ht) ((speciesIndex I).symm i)
  have hYinit : indexedCoordinates (Y 0)=indexedCoordinates x0 := by rw [hY0]
  have hYac := autonomous_classical_ac (transportedIndexedField p sa sb)
    (continuous_transportedIndexedField p sa sb) (indexedCoordinates x0)
    (fun t => indexedCoordinates (Y t)) hYinit hYcont hYder
  have heq : x t=indexedCoordinates (Y t) :=
    huniq (fun t => indexedCoordinates (Y t)) hYac ht
  change Y t=indexedState (x t)
  exact (indexed_state_coordinates (Y t)).symm.trans (congrArg indexedState heq.symm)

end SharedResourceDynamics

namespace SharedResourceSubmission
open SharedResourceRealizations SharedResourceDynamics EndotacticPermanence OAI.Problem326 Set

/-- The full transported permanence statement with ordinary classical
trajectory definitions, preserving compact-initial uniformity. -/
theorem transported_uniform_permanence {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (sa sb : I → I → ℝ) (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j)
    (_hda : ∀ i,sa i i=0) (_hdb : ∀ i,sb i i=0) :
    ∃ K : Set (Species I → ℝ),K.Nonempty ∧ IsCompact K ∧
      (∀ y ∈ K,∀ s,0 < y s) ∧
      ∀ Q : Set (State I),IsCompact (coordinates '' Q) →
        (∀ x ∈ Q,x.Positive) → ∃ T : ℝ,0 ≤ T ∧ ∀ x0 ∈ Q,
          ∃ X,TransportedUniqueForwardFrom p sa sb x0 X ∧
            ∀ t,T ≤ t → coordinates (X t) ∈ K := by
  obtain ⟨K,hKne,hKcompact,hKconv,hKpos,habs,hinv⟩ :=
    indexed_transported_uniform_permanence p hp sa sb hsa hsb
  let K' := finToSpecies '' K
  have hK'ne : K'.Nonempty := hKne.image finToSpecies
  have hK'compact : IsCompact K' := hKcompact.image continuous_finToSpecies
  have hK'pos : ∀ y ∈ K',∀ s,0 < y s := by
    rintro y ⟨v,hv,rfl⟩ s
    exact hKpos hv (speciesIndex I s)
  refine ⟨K',hK'ne,hK'compact,hK'pos,?_⟩
  intro Q hQ hQpos
  let Q' := speciesToFin '' (coordinates '' Q)
  have hQ'compact : IsCompact Q' := hQ.image continuous_speciesToFin
  have hQ'pos : Q' ⊆ {v | PositiveState v} := by
    rintro v ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact (indexed_positive_iff x).mpr (hQpos x hx)
  obtain ⟨T,hT,hprop⟩ := habs Q' hQ'compact hQ'pos
  refine ⟨T,hT,?_⟩
  intro x0 hx0
  have hx0' : indexedCoordinates x0 ∈ Q' :=
    ⟨coordinates x0,⟨x0,hx0,rfl⟩,rfl⟩
  obtain ⟨x,hx,hpos,htrap,huniq⟩ := hprop (indexedCoordinates x0) hx0'
  refine ⟨fun t => indexedState (x t),
    unique_transported_classical_from_indexed p sa sb x0 x hx hpos huniq,?_⟩
  intro t ht
  rw [coordinates_indexedState]
  exact ⟨x t,htrap t ht,rfl⟩

end SharedResourceSubmission
