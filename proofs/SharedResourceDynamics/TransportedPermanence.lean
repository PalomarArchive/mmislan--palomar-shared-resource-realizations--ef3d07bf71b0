module
public import proofs.SharedResourceDynamics.TransportedNetwork
public import proofs.EndotacticPermanence.CompactPermanence

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations EndotacticPermanence OAI.Problem326 Set MeasureTheory

/-- A compact invariant positive trap for the actual transported field.
The trap and compact-initial deadline precede all trajectories. -/
theorem indexed_transported_uniform_permanence {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ)
    (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j) :
    ∃ K : Set (Fin (SpeciesCount I) → ℝ),K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      K ⊆ {x | PositiveState x} ∧
      (∀ Q : Set (Fin (SpeciesCount I) → ℝ),IsCompact Q → Q ⊆ {x | PositiveState x} →
        ∃ T : ℝ,0 ≤ T ∧ ∀ x0 ∈ Q,
          ∃ x : ℝ → (Fin (SpeciesCount I) → ℝ),
            IsCaratheodorySolution (fun _ => transportedIndexedField p sa sb) x0 x ∧
            (∀ t,0 ≤ t → PositiveState (x t)) ∧ (∀ t,T ≤ t → x t ∈ K) ∧
            (∀ y,IsCaratheodorySolution (fun _ => transportedIndexedField p sa sb) x0 y →
              EqOn x y (Ici 0))) ∧
      (∀ x0 ∈ K,∀ x,IsCaratheodorySolution (fun _ => transportedIndexedField p sa sb) x0 x →
        ∀ t,0 ≤ t → x t ∈ K) := by
  classical
  obtain ⟨q,hq,hsc,hendo,hspan,hfield⟩ := transported_field_endotactic_network p hp sa sb hsa hsb
  let source := networkSource q indexedExponents
  let target := networkTarget q indexedExponents
  let B := constantRateBox q
  let c : Fin (SpeciesCount I) → ℝ := fun _ => 1
  have hc : PositiveState c := fun _ => zero_lt_one
  have hclass : positiveClass source target c={x | PositiveState x} := by
    ext x
    simp [positiveClass,source,target,hspan]
  have hk : ∀ e : PositiveEdge q,Measurable (fun _ : ℝ => networkRate q e) :=
    fun _ => measurable_const
  have hkB : ∀ t : ℝ,0 ≤ t → B.Contains (networkRate q) :=
    fun _ _ => constant_rate_contains q
  have hfield' : (fun _ : ℝ => indexedMassAction source target (networkRate q))=
      (fun _ : ℝ => transportedIndexedField p sa sb) := by
    funext t x
    exact hfield x
  obtain ⟨K,hne,hcompact,hconv,hsub,habs,hinv⟩ :=
    endotactic_permanence_compact source target hendo B c hc
  rw [hclass] at hsub habs
  refine ⟨K,hne,hcompact,hconv,hsub,?_,?_⟩
  · intro Q hQ hQsub
    obtain ⟨T,hT,hprop⟩ := habs Q hQ hQsub
    refine ⟨T,hT,?_⟩
    intro x0 hx0
    obtain ⟨x,hx,hpos,htrap,huniq⟩ := hprop x0 hx0
      (fun _ => networkRate q) hk hkB
    rw [hfield'] at hx huniq
    refine ⟨x,hx,?_,htrap,huniq⟩
    intro t ht
    simpa only [hclass,mem_ofPred_eq] using hpos t ht
  · intro x0 hx0 x hx t ht
    rw [← hfield'] at hx
    exact hinv x0 hx0 (fun _ => networkRate q) hk hkB x hx t ht

end SharedResourceDynamics
