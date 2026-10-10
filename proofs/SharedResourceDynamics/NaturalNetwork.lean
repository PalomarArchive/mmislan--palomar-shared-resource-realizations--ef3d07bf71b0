module
public import proofs.SharedResourceDynamics.GraphGeometry
public import proofs.EndotacticPermanence.MassActionModel

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations EndotacticPermanence OAI.Problem326

/-- Index only supported edges: zero coefficients do not enter the positive
rate box used by the permanence theorem. -/
abbrev PositiveEdge {C : Type*} (q : C → C → ℝ) :=
  {ct : C × C // 0 < q ct.1 ct.2}

noncomputable instance positiveEdgeFintype {C : Type*} [Fintype C]
    (q : C → C → ℝ) : Fintype (PositiveEdge q) := by
  classical
  unfold PositiveEdge
  infer_instance

def networkSource {C : Type*} {d : ℕ} (q : C → C → ℝ)
    (y : C → Fin d → ℕ) (e : PositiveEdge q) := y e.val.1

def networkTarget {C : Type*} {d : ℕ} (q : C → C → ℝ)
    (y : C → Fin d → ℕ) (e : PositiveEdge q) := y e.val.2

noncomputable def networkRate {C : Type*} (q : C → C → ℝ)
    (e : PositiveEdge q) : ℝ := q e.val.1 e.val.2

noncomputable def constantRateBox {C : Type*} (q : C → C → ℝ) :
    PositiveRateBox (PositiveEdge q) where
  lower := networkRate q
  upper := networkRate q
  lower_pos := fun e => e.property
  lower_le_upper := fun _ => le_rfl

theorem constant_rate_contains {C : Type*} (q : C → C → ℝ) :
    (constantRateBox q).Contains (networkRate q) := fun _ => ⟨le_rfl,le_rfl⟩

theorem dot_network_reaction {C : Type*} {d : ℕ} (q : C → C → ℝ)
    (y : C → Fin d → ℕ) (r : Fin d → ℝ) (e : PositiveEdge q) :
    dot r (reactionVector (networkSource q y) (networkTarget q y) e)=
      dot r (fun i => (y e.val.2 i:ℝ))-dot r (fun i => (y e.val.1 i:ℝ)) := by
  simp [reactionVector,networkSource,networkTarget,dot,
    mul_sub,Finset.sum_sub_distrib]

/-- Strong connectivity derives the precise natural-exponent endotactic
condition required by the checked supplier. -/
theorem strongly_connected_network_endotactic {C : Type*} {d : ℕ}
    (q : C → C → ℝ) (y : C → Fin d → ℕ) (hq : StronglyConnected q) :
    Endotactic (networkSource q y) (networkTarget q y) := by
  intro r e he
  rw [dot_network_reaction] at he
  obtain ⟨a,b,hab,hup,hbefore⟩ := strong_connectivity_endotactic_heights q hq
    (fun c => dot r (fun i => (y c i:ℝ))) e.val.1 e.val.2 (by linarith)
  refine ⟨⟨(a,b),hab⟩,?_,hbefore⟩
  rw [dot_network_reaction]
  exact sub_pos.mpr hup

theorem network_span_eq_supported {C : Type*} {d : ℕ}
    (q : C → C → ℝ) (y : C → Fin d → ℕ) :
    stoichiometricSubspace (networkSource q y) (networkTarget q y)=
      supportedReactionSpan q (fun c i => (y c i:ℝ)) := by
  apply congrArg (Submodule.span ℝ)
  ext v
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨e.val.1,e.val.2,e.property,rfl⟩
  · rintro ⟨c,t,hct,rfl⟩
    exact ⟨⟨(c,t),hct⟩,rfl⟩

/-- A zero complex and all coordinate unit complexes make the reaction span
the entire ambient space. The path argument supplies the generators. -/
theorem strongly_connected_network_full_span {C : Type*} {d : ℕ}
    (q : C → C → ℝ) (y : C → Fin d → ℕ) (hq : StronglyConnected q)
    (c0 : C) (hy0 : (fun i => (y c0 i:ℝ))=0)
    (hbasis : ∀ i : Fin d, ∃ c, (fun j => (y c j:ℝ))=Pi.single i 1) :
    stoichiometricSubspace (networkSource q y) (networkTarget q y)=⊤ := by
  classical
  rw [network_span_eq_supported]
  let S := supportedReactionSpan q (fun c i => (y c i:ℝ))
  have hu (i : Fin d) : Pi.single i (1:ℝ) ∈ S := by
    obtain ⟨c,hc⟩ := hbasis i
    have h := strongly_connected_difference_mem_span q hq
      (fun c i => (y c i:ℝ)) c0 c
    simpa [hy0,hc] using h
  apply top_unique
  intro v _
  have hv : v=∑ i : Fin d, v i • Pi.single i (1:ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  rw [hv]
  exact S.sum_mem (fun i _ => S.smul_mem (v i) (hu i))

/-- Positive-edge indexing preserves the entire ordinary field, including
boundary states. Nonpositive coefficients vanish because the rates are
nonnegative. -/
theorem indexed_network_field {C : Type*} [Fintype C] {d : ℕ}
    (q : C → C → ℝ) (y : C → Fin d → ℕ) (hq : ∀ c t, 0 ≤ q c t)
    (x : Fin d → ℝ) (i : Fin d) :
    indexedMassAction (networkSource q y) (networkTarget q y) (networkRate q) x i=
      ∑ c,∑ t,q c t*(∏ j,x j^y c j)*((y t i:ℝ)-y c i) := by
  classical
  let f : C × C → ℝ := fun ct =>
    q ct.1 ct.2*(∏ j,x j^y ct.1 j)*((y ct.2 i:ℝ)-y ct.1 i)
  have hsum : (∑ ct : C × C,f ct)=∑ e : PositiveEdge q,f e.val := by
    apply Finset.sum_congr_set {ct : C × C | 0 < q ct.1 ct.2} f
      (fun e => f e.val)
    · intro _ _
      rfl
    · intro ct hct
      have hz : q ct.1 ct.2=0 := le_antisymm (le_of_not_gt hct) (hq _ _)
      simp [f,hz]
  calc
    _ = ∑ e : PositiveEdge q,f e.val := by
      simp [indexedMassAction,networkSource,networkTarget,networkRate,
        reactionVector,monomial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f]
    _ = ∑ ct : C × C,f ct := hsum.symm
    _ = _ := by simp [Fintype.sum_prod_type,f]

end SharedResourceDynamics
