module
public import proofs.SharedResourceRealizations.Circulation

@[expose] public section

namespace SharedResourceRealizations

universe u v w

/-- Eliminate a balanced vertex whose coefficient row vanishes. Self loops are
harmless throughout the reduction and may be discarded at the endpoint. -/
theorem eliminate_zero_vertex {C S : Type*} [Fintype C]
    (y : Option C → S → ℝ) (b : C → S → ℝ)
    (q : Option C → Option C → ℝ)
    (hn : ∀ c t, 0 ≤ q c t)
    (hb : ∀ c, ∑ t, q c t=∑ t, q t c)
    (hd : ∀ c s, ∑ t, q c t*(y t s-y c s)=Option.elim c 0 (fun c => b c s)) :
    ∃ r : C → C → ℝ, (∀ c t, 0 ≤ r c t) ∧
      (∀ c, ∑ t, r c t=∑ t, r t c) ∧
      (∀ c s, ∑ t, r c t*(y (some t) s-y (some c) s)=b c s) := by
  classical
  let d := ∑ t : C, q none (some t)
  have hin : (∑ t : C, q (some t) none)=d := by
    have h := hb none
    simp only [Fintype.sum_option] at h
    dsimp [d]
    linarith
  have hd0 : 0 ≤ d := Finset.sum_nonneg (fun t _ => hn none (some t))
  by_cases hz : d=0
  · have hout : ∀ t, q none (some t)=0 := by
      have hsum : (∑ t : C, q none (some t))=0 := hz
      intro t
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hn none (some t))).mp hsum t (Finset.mem_univ t)
    have hin0 : ∀ t, q (some t) none=0 := by
      have hsum : (∑ t : C, q (some t) none)=0 := hin.trans hz
      intro t
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hn (some t) none)).mp hsum t (Finset.mem_univ t)
    refine ⟨fun c t => q (some c) (some t),fun c t => hn _ _,?_,?_⟩
    · intro c
      have h := hb (some c)
      simpa [Fintype.sum_option,hout,hin0] using h
    · intro c s
      have h := hd (some c) s
      simpa [Fintype.sum_option,hin0] using h
  · have hp : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hz)
    let r : C → C → ℝ := fun c t => q (some c) (some t)+q (some c) none/d*q none (some t)
    have hrow : ∀ c, (∑ t, r c t)=(∑ t, q (some c) (some t))+q (some c) none := by
      intro c
      dsimp [r]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      change _+q (some c) none/d*d=_
      rw [div_mul_cancel₀ _ hz]
    have hcol : ∀ c, (∑ t, r t c)=(∑ t, q (some t) (some c))+q none (some c) := by
      intro c
      dsimp [r]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,hin]
      rw [div_self hz,one_mul]
    refine ⟨r,fun c t => add_nonneg (hn _ _) (mul_nonneg (div_nonneg (hn _ _) hp.le) (hn _ _)),?_,?_⟩
    · intro c
      rw [hrow,hcol]
      have h := hb (some c)
      simpa only [Fintype.sum_option,add_comm] using h
    · intro c s
      have hv : (∑ t : C, q none (some t)*(y (some t) s-y none s))=0 := by
        simpa [Fintype.sum_option] using hd none s
      have hshift : (∑ t : C, q none (some t)*(y (some t) s-y (some c) s))=
          d*(y none s-y (some c) s) := by
        calc
          _ = (∑ t : C, q none (some t)*(y (some t) s-y none s))+
              (∑ t : C, q none (some t))*(y none s-y (some c) s) := by
            rw [Finset.sum_mul,← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _
            ring
          _ = _ := by rw [hv,zero_add]
      have hc := hd (some c) s
      simp only [Fintype.sum_option,Option.elim_some] at hc
      dsimp [r]
      simp only [add_mul,Finset.sum_add_distrib]
      have hf : (∑ t : C, q (some c) none/d*q none (some t)*(y (some t) s-y (some c) s))=
          q (some c) none*(y none s-y (some c) s) := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum,hshift]
        field_simp
      rw [hf]
      simpa only [add_comm] using hc

def BalancedRows {C S : Type*} [Fintype C] (y b : C → S → ℝ)
    (q : C → C → ℝ) : Prop :=
  (∀ c t, 0 ≤ q c t) ∧ (∀ c, ∑ t, q c t=∑ t, q t c) ∧
    (∀ c s, ∑ t, q c t*(y t s-y c s)=b c s)

theorem balancedRows_equiv {C D S : Type*} [Fintype C] [Fintype D]
    (e : C ≃ D) (y b : D → S → ℝ) (q : D → D → ℝ)
    (h : BalancedRows y b q) :
    BalancedRows (fun c => y (e c)) (fun c => b (e c)) (fun c t => q (e c) (e t)) := by
  refine ⟨fun c t => h.1 _ _,?_,?_⟩
  · intro c
    change (∑ t, q (e c) (e t))=∑ t, q (e t) (e c)
    rw [e.sum_comp (fun t => q (e c) t),e.sum_comp (fun t => q t (e c))]
    exact h.2.1 _
  · intro c s
    change (∑ t, q (e c) (e t)*(y (e t) s-y (e c) s))=b (e c) s
    rw [e.sum_comp (fun t => q (e c) t*(y t s-y (e c) s))]
    exact h.2.2 _ _

def sumOptionEquiv (C E : Type*) : C ⊕ Option E ≃ Option (C ⊕ E) where
  toFun := Sum.elim (fun c => some (.inl c)) (Option.map Sum.inr)
  invFun := fun x => Option.elim x (.inr none) (Sum.elim Sum.inl (fun e => .inr (some e)))
  left_inv := by intro x; cases x with
    | inl c => rfl
    | inr e => cases e <;> rfl
  right_inv := by intro x; cases x with
    | none => rfl
    | some x => cases x <;> rfl

/-- Arbitrarily many zero coefficient rows can be removed from a finite balanced
flux realization. Vertices may be indexed with repeated geometric coordinates. -/
theorem source_reduction {C : Type u} {E : Type v} {S : Type w} [Fintype C] [Fintype E]
    (y : C → S → ℝ) (b : C → S → ℝ) (z : E → S → ℝ)
    (q : (C ⊕ E) → (C ⊕ E) → ℝ)
    (h : BalancedRows (Sum.elim y z) (Sum.elim b (fun _ _ => 0)) q) :
    ∃ r : C → C → ℝ, BalancedRows y b r := by
  classical
  have H : ∀ (E : Type v) [Fintype E], ∀ (z : E → S → ℝ)
      (q : (C ⊕ E) → (C ⊕ E) → ℝ),
      BalancedRows (Sum.elim y z) (Sum.elim b (fun _ _ => 0)) q →
      ∃ r : C → C → ℝ, BalancedRows y b r := by
    intro E inst
    refine Fintype.induction_empty_option (P := fun E _ => ∀ (z : E → S → ℝ)
      (q : (C ⊕ E) → (C ⊕ E) → ℝ),
      BalancedRows (Sum.elim y z) (Sum.elim b (fun _ _ => 0)) q →
      ∃ r : C → C → ℝ, BalancedRows y b r) ?_ ?_ ?_ E
    · intro E F _ e ih z q h
      let : Fintype E := Fintype.ofEquiv F e.symm
      let f := Equiv.sumCongr (Equiv.refl C) e
      have hh := balancedRows_equiv f (Sum.elim y z) (Sum.elim b (fun _ _ => 0)) q h
      have hy : (fun c => Sum.elim y z (f c))=Sum.elim y (fun k => z (e k)) := by
        funext c; cases c <;> rfl
      have hb : (fun c => Sum.elim b (fun _ _ => 0) (f c))=Sum.elim b (fun _ _ => 0) := by
        funext c; cases c <;> rfl
      rw [hy,hb] at hh
      exact ih (fun k => z (e k)) (fun c t => q (f c) (f t)) hh
    · intro z q h
      refine ⟨fun c t => q (.inl c) (.inl t),fun c t => h.1 _ _,?_,?_⟩
      · intro c
        simpa [Fintype.sum_sum_type] using h.2.1 (.inl c)
      · intro c s
        simpa [Fintype.sum_sum_type] using h.2.2 (.inl c) s
    · intro E _ ih z q h
      let e := sumOptionEquiv C E
      let Y := fun t => Sum.elim y z (e.symm t)
      let B := fun t : C ⊕ E => Sum.elim b (fun _ _ => 0) t
      let Q := fun c t => q (e.symm c) (e.symm t)
      have hh := balancedRows_equiv e.symm (Sum.elim y z) (Sum.elim b (fun _ _ => 0)) q h
      have hd : ∀ c s, ∑ t, Q c t*(Y t s-Y c s)=Option.elim c 0 (fun c => B c s) := by
        intro c s
        have hc := hh.2.2 c s
        cases c with
        | none => simpa [Y,Q,e,sumOptionEquiv] using hc
        | some c => cases c <;> simpa [Y,Q,B,e,sumOptionEquiv] using hc
      obtain ⟨r,hr⟩ := eliminate_zero_vertex Y B Q hh.1 hh.2.1 hd
      apply ih (fun k => z (some k)) r
      simpa [BalancedRows,Y,B,e,sumOptionEquiv] using hr
  exact H E z q h

end SharedResourceRealizations
