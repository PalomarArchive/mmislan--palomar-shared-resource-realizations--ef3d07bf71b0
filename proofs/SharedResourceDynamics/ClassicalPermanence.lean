module
public import proofs.SharedResourceDynamics.IndexedPermanence
public import proofs.SharedResourceDynamics.AutonomousRegularity
public import proofs.SharedResourceDynamics.DynamicsDefinitions

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission EndotacticPermanence OAI.Problem326 Set

noncomputable def speciesToFin {I : Type*} [Fintype I]
    (x : Species I → ℝ) : Fin (SpeciesCount I) → ℝ :=
  fun i => x ((speciesIndex I).symm i)

noncomputable def finToSpecies {I : Type*} [Fintype I]
    (x : Fin (SpeciesCount I) → ℝ) : Species I → ℝ :=
  fun s => x (speciesIndex I s)

theorem continuous_speciesToFin {I : Type*} [Fintype I] :
    Continuous (speciesToFin (I:=I)) := continuous_pi (fun _ => continuous_apply _)

theorem continuous_finToSpecies {I : Type*} [Fintype I] :
    Continuous (finToSpecies (I:=I)) := continuous_pi (fun _ => continuous_apply _)

theorem coordinates_indexedState {I : Type*} [Fintype I]
    (x : Fin (SpeciesCount I) → ℝ) : coordinates (indexedState x)=finToSpecies x :=
  coordinates_fromCoordinates _

theorem continuous_indexedField {I : Type*} [Fintype I] [DecidableEq I] (p : Rates I) :
    Continuous (indexedField p) := by
  have hc : Continuous (coordinateField p) :=
    continuous_iff_continuousAt.mpr (fun x => (hasFDerivAt_original_field p x).continuousAt)
  change Continuous (fun x => speciesToFin (coordinateField p (finToSpecies x)))
  exact continuous_speciesToFin.comp (hc.comp continuous_finToSpecies)

/-- Translate the actual indexed solution and its ambient uniqueness into
the classical State-valued predicate used by the independent statement. -/
theorem unique_classical_from_indexed {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x0 : State I) (x : ℝ → (Fin (SpeciesCount I) → ℝ))
    (hx : IsCaratheodorySolution (fun _ => indexedField p) (indexedCoordinates x0) x)
    (hpos : ∀ t,0 ≤ t → PositiveState (x t))
    (huniq : ∀ y,IsCaratheodorySolution (fun _ => indexedField p)
      (indexedCoordinates x0) y → EqOn x y (Ici 0)) :
    UniqueForwardFrom p x0 (fun t => indexedState (x t)) := by
  have hreg := autonomous_ac_classical (indexedField p) (continuous_indexedField p) _ x hx
  have hX0 : indexedState (x 0)=x0 := by
    rw [hx.1,indexed_state_coordinates]
  have hforward : ForwardSolution p (fun t => indexedState (x t)) := by
    refine ⟨?_,?_,?_⟩
    · simpa only [coordinates_indexedState,Function.comp_def] using
        continuous_finToSpecies.comp_continuousOn hreg.1
    · intro t ht
      rw [show (fun s => coordinates (indexedState (x s)))=
        (fun s => finToSpecies (x s)) from funext (fun _ => coordinates_indexedState _)]
      apply hasDerivWithinAt_pi.mpr
      intro s
      simpa only [finToSpecies,indexedField,Equiv.symm_apply_apply] using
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
      (indexedField p (indexedCoordinates (Y t))) (Ici 0) t := by
    intro t ht
    apply hasDerivWithinAt_pi.mpr
    intro i
    simpa only [indexedCoordinates,indexedField,indexed_state_coordinates] using
      hasDerivWithinAt_pi.mp (hY.2.1 t ht) ((speciesIndex I).symm i)
  have hYinit : indexedCoordinates (Y 0)=indexedCoordinates x0 := by rw [hY0]
  have hYac := autonomous_classical_ac (indexedField p) (continuous_indexedField p)
    (indexedCoordinates x0) (fun t => indexedCoordinates (Y t)) hYinit hYcont hYder
  have heq : x t=indexedCoordinates (Y t) :=
    huniq (fun t => indexedCoordinates (Y t)) hYac ht
  change Y t=indexedState (x t)
  exact (indexed_state_coordinates (Y t)).symm.trans (congrArg indexedState heq.symm)

end SharedResourceDynamics

namespace SharedResourceSubmission
open SharedResourceRealizations SharedResourceDynamics EndotacticPermanence OAI.Problem326 Set

/-- Uniform permanence with exactly the ordinary classical trajectory
semantics in the independent statement. The positive compact trap and the
compact-initial deadline are conclusions, independent of initial choices. -/
theorem uniform_permanence {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    ∃ K : Set (Species I → ℝ), K.Nonempty ∧ IsCompact K ∧
      (∀ y ∈ K,∀ s,0 < y s) ∧
      ∀ Q : Set (State I),IsCompact (coordinates '' Q) →
        (∀ x ∈ Q,x.Positive) → ∃ T : ℝ,0 ≤ T ∧
          ∀ x0 ∈ Q,∃ X,UniqueForwardFrom p x0 X ∧
            ∀ t,T ≤ t → coordinates (X t) ∈ K := by
  obtain ⟨K,hKne,hKcompact,hKconv,hKpos,habs,hinv⟩ :=
    indexed_original_uniform_permanence p hp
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
  refine ⟨fun t => indexedState (x t),unique_classical_from_indexed p x0 x hx hpos huniq,?_⟩
  intro t ht
  rw [coordinates_indexedState]
  exact ⟨x t,htrap t ht,rfl⟩

end SharedResourceSubmission
