module
public import proofs.SharedResourceRealizations.WeakConnectivity

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

/-- A path crossing a height level has an upward edge whose source lies
strictly below that level. This is the structural endotacticity bridge. -/
theorem upward_edge_before_level {C : Type*} (q : C → C → ℝ) (f : C → ℝ)
    {a b : C} (h : Relation.ReflTransGen (fun c t => 0 < q c t) a b) :
    ∀ level : ℝ, f a < level → level ≤ f b →
      ∃ c t, 0 < q c t ∧ f c < f t ∧ f c < level := by
  induction h with
  | refl =>
    intro level ha hb
    exact (not_lt_of_ge hb ha).elim
  | @tail b c hprev hedge ih =>
    intro level ha hb
    by_cases hbelow : f b < level
    · exact ⟨b,c,hedge,hbelow.trans_le hb,hbelow⟩
    · exact ih level ha (le_of_not_gt hbelow)

theorem strong_connectivity_endotactic_heights {C : Type*}
    (q : C → C → ℝ) (hq : StronglyConnected q) (f : C → ℝ)
    (c t : C) (hdown : f t < f c) :
    ∃ a b, 0 < q a b ∧ f a < f b ∧ f a < f c :=
  upward_edge_before_level q f (hq t c) (f c) hdown le_rfl

def supportedReactionSpan {C V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : C → C → ℝ) (y : C → V) : Submodule ℝ V :=
  Submodule.span ℝ {v | ∃ c t, 0 < q c t ∧ v=y t-y c}

/-- Telescoping paths place the difference of their endpoint complexes
in the reaction span; no full-rank assumption is supplied. -/
theorem path_difference_mem_span {C V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : C → C → ℝ) (y : C → V) {a b : C}
    (h : Relation.ReflTransGen (fun c t => 0 < q c t) a b) :
    y b-y a ∈ supportedReactionSpan q y := by
  induction h with
  | refl => simp [supportedReactionSpan]
  | @tail b c hprev hedge ih =>
    have he : y c-y b ∈ supportedReactionSpan q y :=
      Submodule.subset_span ⟨b,c,hedge,rfl⟩
    have hid : y c-y a=(y b-y a)+(y c-y b) := by abel
    rw [hid]
    exact (supportedReactionSpan q y).add_mem ih he

theorem strongly_connected_difference_mem_span {C V : Type*}
    [AddCommGroup V] [Module ℝ V] (q : C → C → ℝ) (hq : StronglyConnected q)
    (y : C → V) (a b : C) : y b-y a ∈ supportedReactionSpan q y :=
  path_difference_mem_span q y (hq a b)

end SharedResourceDynamics
