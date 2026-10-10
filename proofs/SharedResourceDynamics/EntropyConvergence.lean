module
public import proofs.SharedResourceDynamics.SharedEntropy
public import proofs.SharedResourceDynamics.CompactLyapunov

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission Set Filter
open scoped Topology

/-- Compose entropy with the actual ODE and an eventual compact positive
trap. All strictness and regularity hypotheses are proved by the model
endpoints below, rather than added to their statements. -/
theorem positive_entropy_compact_convergence {S : Type*} [Fintype S]
    (xref : S → ℝ) (href : ∀ s,0 < xref s)
    (F : (S → ℝ) → (S → ℝ)) (hF : Continuous F)
    (hstrict : ∀ x : S → ℝ,(∀ s,0 < x s) → x ≠ xref → entropyFieldDerivative xref F x < 0)
    (X : ℝ → (S → ℝ)) (hX : ContinuousOn X (Ici 0))
    (hpos : ∀ t,0 ≤ t → ∀ s,0 < X t s)
    (hder : ∀ t,0 ≤ t → HasDerivWithinAt X (F (X t)) (Ici 0) t)
    (K : Set (S → ℝ)) (hK : IsCompact K) (hKpos : ∀ x ∈ K,∀ s,0 < x s)
    (T : ℝ) (hT : 0 ≤ T) (htrap : ∀ t,T ≤ t → X t ∈ K) :
    Tendsto X atTop (𝓝 xref) := by
  have hEc : ContinuousOn (relativeEntropy xref) K := fun x hx =>
    (continuousAt_relative_entropy xref x (hKpos x hx)).continuousWithinAt
  have hDc : ContinuousOn (entropyFieldDerivative xref F) K := fun x hx =>
    (continuousAt_entropy_field_derivative xref x F hF.continuousAt (hKpos x hx)).continuousWithinAt
  have hUc : ContinuousOn (fun t => relativeEntropy xref (X t)) (Ici 0) := by
    intro t ht
    exact (continuousAt_relative_entropy xref (X t) (hpos t ht)).comp_continuousWithinAt (hX t ht)
  apply compact_strict_lyapunov_convergence X xref (relativeEntropy xref)
    (entropyFieldDerivative xref F) K T hT hK htrap hEc hDc
    (relative_entropy_self xref)
    (fun x hx hne => relative_entropy_positive xref x href (hKpos x hx) hne)
    (fun x hx hne => hstrict x (hKpos x hx) hne) hUc
  · intro t ht
    exact relative_entropy_curve_derivative xref X (F (X t)) (Ici 0) t (hpos t ht) (hder t ht)
  · intro t ht
    exact relative_entropy_nonneg xref (X t) href (hpos t ht)
  · intro t ht
    by_cases h : X t=xref
    · simp [h]
    · exact (hstrict (X t) (hpos t ht) h).le

theorem positive_from_coordinates {I : Type*} (x : Species I → ℝ) (hx : ∀ s,0 < x s) :
    (fromCoordinates x).Positive :=
  ⟨fun i => ⟨hx (.inl (i,0)),hx (.inl (i,1))⟩,hx (.inr 0),hx (.inr 1)⟩

theorem original_positive_entropy_convergence {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (xstar : State I) (hxstar : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (coefficient p)) (X : ℝ → State I)
    (hX : ForwardSolution p X) (K : Set (Species I → ℝ)) (hK : IsCompact K)
    (hKpos : ∀ x ∈ K,∀ s,0 < x s) (T : ℝ) (hT : 0 ≤ T)
    (htrap : ∀ t,T ≤ t → coordinates (X t) ∈ K) :
    Tendsto (fun t => coordinates (X t)) atTop (𝓝 (coordinates xstar)) := by
  have hF : Continuous (coordinateField p) :=
    continuous_iff_continuousAt.mpr (fun x => (hasFDerivAt_original_field p x).continuousAt)
  apply positive_entropy_compact_convergence (coordinates xstar) (coordinates_positive xstar hxstar)
    (coordinateField p) hF _ (fun t => coordinates (X t)) hX.1
    (fun t ht => coordinates_positive (X t) (hX.2.2 t ht)) _ K hK hKpos T hT htrap
  · intro y hy hne
    have h := original_entropy_strict p hp xstar hxstar hcb (fromCoordinates y)
      (positive_from_coordinates y hy) (by simpa only [coordinates_fromCoordinates] using hne)
    simpa only [entropyFieldDerivative,coordinateField,coordinates_fromCoordinates] using h
  · intro t ht
    have hstate : fromCoordinates (coordinates (X t))=X t := by cases X t; rfl
    simpa only [coordinateField,hstate] using hX.2.1 t ht

theorem transported_positive_entropy_convergence {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ)
    (xstar : State I) (hxstar : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb)) (X : ℝ → State I)
    (hX : TransportedForwardSolution p sa sb X) (K : Set (Species I → ℝ)) (hK : IsCompact K)
    (hKpos : ∀ x ∈ K,∀ s,0 < x s) (T : ℝ) (hT : 0 ≤ T)
    (htrap : ∀ t,T ≤ t → coordinates (X t) ∈ K) :
    Tendsto (fun t => coordinates (X t)) atTop (𝓝 (coordinates xstar)) := by
  apply positive_entropy_compact_convergence (coordinates xstar) (coordinates_positive xstar hxstar)
    (transportedCoordinateField p sa sb) (continuous_transportedCoordinateField p sa sb)
    _ (fun t => coordinates (X t)) hX.1
    (fun t ht => coordinates_positive (X t) (hX.2.2 t ht)) _ K hK hKpos T hT htrap
  · intro y hy hne
    have h := transported_entropy_strict p hp sa sb xstar hxstar hcb (fromCoordinates y)
      (positive_from_coordinates y hy) (by simpa only [coordinates_fromCoordinates] using hne)
    simpa only [entropyFieldDerivative,transportedCoordinateField,coordinates_fromCoordinates] using h
  · intro t ht
    have hstate : fromCoordinates (coordinates (X t))=X t := by cases X t; rfl
    simpa only [transportedCoordinateField,hstate] using hX.2.1 t ht

end SharedResourceDynamics

namespace SharedResourceSubmission
open SharedResourceRealizations SharedResourceDynamics Set
open scoped Topology

theorem complex_balanced_global_convergence {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (xstar : State I) (hx : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (coefficient p)) :
    ∀ x0 : State I,x0.Positive → ∃ X,UniqueForwardFrom p x0 X ∧
      Filter.Tendsto (fun t => coordinates (X t)) Filter.atTop (𝓝 (coordinates xstar)) := by
  obtain ⟨K,hKne,hKcompact,hKpos,habs⟩ := uniform_permanence p hp
  intro x0 hx0
  have hQ : IsCompact (coordinates '' ({x0} : Set (State I))) := by
    simpa only [image_singleton] using (isCompact_singleton : IsCompact {coordinates x0})
  obtain ⟨T,hT,hprop⟩ := habs {x0} hQ (by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact hx0)
  obtain ⟨X,hX,htrap⟩ := hprop x0 (mem_singleton x0)
  exact ⟨X,hX,original_positive_entropy_convergence p hp xstar hx hcb X hX.2.1
    K hKcompact hKpos T hT htrap⟩

theorem transported_complex_balanced_global_convergence {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (sa sb : I → I → ℝ) (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j)
    (hda : ∀ i,sa i i=0) (hdb : ∀ i,sb i i=0)
    (xstar : State I) (hx : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb)) :
    ∀ x0 : State I,x0.Positive → ∃ X,TransportedUniqueForwardFrom p sa sb x0 X ∧
      Filter.Tendsto (fun t => coordinates (X t)) Filter.atTop (𝓝 (coordinates xstar)) := by
  obtain ⟨K,hKne,hKcompact,hKpos,habs⟩ := transported_uniform_permanence p hp sa sb hsa hsb hda hdb
  intro x0 hx0
  have hQ : IsCompact (coordinates '' ({x0} : Set (State I))) := by
    simpa only [image_singleton] using (isCompact_singleton : IsCompact {coordinates x0})
  obtain ⟨T,hT,hprop⟩ := habs {x0} hQ (by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact hx0)
  obtain ⟨X,hX,htrap⟩ := hprop x0 (mem_singleton x0)
  exact ⟨X,hX,transported_positive_entropy_convergence p hp sa sb xstar hx hcb X hX.2.1
    K hKcompact hKpos T hT htrap⟩

end SharedResourceSubmission
