module
public import proofs.SharedResourceRealizations.WeakRealization

@[expose] public section

namespace SharedResourceRealizations

theorem edgeMatrix_ge {C E : Type*} [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (hq : ∀ r, 0 ≤ q r) (r : E) :
    q r ≤ edgeMatrix s t q (s r) (t r) := by
  have h := Finset.single_le_sum
    (fun a (_ : a ∈ Finset.univ) => show 0 ≤ (if s a=s r ∧ t a=t r then q a else 0) by
      split_ifs
      · exact hq a
      · exact le_rfl) (Finset.mem_univ r)
  simpa [edgeMatrix] using h

theorem weak_connectivity_fluxes {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    (∀ i (k : Fin 12), k ≠ 7 → 0 < edgeFlux (weakData p) (.inl (i,k))) ∧
    (∀ k : Fin 7, k=0 ∨ k=3 ∨ k=5 ∨ k=6 → 0 < edgeFlux (weakData p) (.inr k)) := by
  have hH := weakH_pos p hp
  have ha := weakData_admissible p hp
  have hb := weakData_balanced p hp
  have hV : 0 < (weakData p).V := mul_pos (by linarith [hp.2.2.2]) hH
  have htV : tau (weakData p) < (weakData p).V :=
    max_lt hV (by dsimp [weakData]; linarith)
  have hsum : 0 < ∑ i, K (weakData p) i := by
    simp_rw [weakData_K]
    exact Finset.sum_pos (fun i _ => (kappa_bounds p hp i).1) Finset.univ_nonempty
  have htK : tau (weakData p) < ∑ i, K (weakData p) i := by
    apply max_lt hsum
    rw [hb.2]
    dsimp [weakData]
    nlinarith [mul_pos hp.2.2.2 hH]
  constructor
  · intro i k hk
    have hbounds := kappa_bounds p hp i
    have hjp : jp (weakData p) i=kappa p i := by
      rw [jp,weakData_J p hp,max_eq_left hbounds.1.le]
    have hjm : jm (weakData p) i=0 := by
      rw [jm,weakData_J p hp,max_eq_right (by linarith : -kappa p i ≤ 0)]
    have hT : p.e i*(p.b i-kappa p i/p.e i)=p.e i*p.b i-kappa p i := by
      field_simp [(hp.1 i).2.2.ne']
    fin_cases k <;> norm_num [Fin.ext_iff] at hk <;> simp [edgeFlux,hjp,hjm] <;>
      (try rw [weakData_K]) <;> (try dsimp [weakData]) <;>
      linarith [(hp.1 i).1,(hp.1 i).2.1]
  · intro k hk
    rcases hk with rfl | rfl | rfl | rfl
    · simpa [edgeFlux,weakData] using hH
    · simpa [edgeFlux] using hV
    · simp [edgeFlux]; linarith
    · simp [edgeFlux]; linarith

def StronglyConnected {C : Type*} (q : C → C → ℝ) : Prop :=
  ∀ c t, Relation.ReflTransGen (fun c t => 0 < q c t) c t

theorem weak_flux_strongly_connected {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) : StronglyConnected (flux (weakData p)) := by
  let R : Complex I → Complex I → Prop := fun c t => 0 < flux (weakData p) c t
  have hnn := edgeFlux_nonneg (weakData p) (weakData_balanced p hp) (weakData_admissible p hp)
  have hpos := weak_connectivity_fluxes p hp
  have hedge : ∀ r : FluxEdge I, 0 < edgeFlux (weakData p) r →
      Relation.ReflTransGen R (edgeSource r) (edgeTarget r) := by
    intro r hr
    apply Relation.ReflTransGen.single
    exact lt_of_lt_of_le hr (edgeMatrix_ge edgeSource edgeTarget _ hnn r)
  have hpriv : ∀ i (k : Fin 12), k ≠ 7 →
      Relation.ReflTransGen R (edgeSource (.inl (i,k))) (edgeTarget (.inl (i,k))) :=
    fun i k hk => hedge _ (hpos.1 i k hk)
  have hshared : ∀ k : Fin 7, k=0 ∨ k=3 ∨ k=5 ∨ k=6 →
      Relation.ReflTransGen R (edgeSource (.inr k)) (edgeTarget (.inr k)) :=
    fun k hk => hedge _ (hpos.2 k hk)
  have h0A : ∀ i, Relation.ReflTransGen R (.inr 0) (.inl (i,0)) :=
    fun i => by simpa [edgeSource,edgeTarget] using hpriv i 0 (by decide)
  have h0B : ∀ i, Relation.ReflTransGen R (.inr 0) (.inl (i,1)) :=
    fun i => by simpa [edgeSource,edgeTarget] using hpriv i 1 (by decide)
  have hA0 : ∀ i, Relation.ReflTransGen R (.inl (i,0)) (.inr 0) :=
    fun i => by simpa [edgeSource,edgeTarget] using hpriv i 6 (by decide)
  have hB0 : ∀ i, Relation.ReflTransGen R (.inl (i,1)) (.inr 0) :=
    fun i => by simpa [edgeSource,edgeTarget] using hpriv i 10 (by decide)
  have hZH : Relation.ReflTransGen R (.inr 1) (.inr 2) := by
    simpa [edgeSource,edgeTarget] using hshared 0 (by simp)
  have hH0 : Relation.ReflTransGen R (.inr 2) (.inr 0) := by
    simpa [edgeSource,edgeTarget] using hshared 6 (by simp)
  have hZZH : Relation.ReflTransGen R (.inr 3) (.inr 2) := by
    simpa [edgeSource,edgeTarget] using hshared 3 (by simp)
  have hHZZ : Relation.ReflTransGen R (.inr 2) (.inr 3) := by
    simpa [edgeSource,edgeTarget] using hshared 5 (by simp)
  obtain ⟨i⟩ := ‹Nonempty I›
  have hAZ : Relation.ReflTransGen R (.inl (i,0)) (.inr 1) := by
    simpa [edgeSource,edgeTarget] using hpriv i 5 (by decide)
  have h0Z := (h0A i).trans hAZ
  have h0H := h0Z.trans hZH
  have h0ZZ := h0H.trans hHZZ
  have hfrom : ∀ c, Relation.ReflTransGen R (.inr 0) c := by
    intro c
    rcases c with ⟨j,k⟩ | k
    · fin_cases k
      · exact h0A j
      · exact h0B j
      · have h := hpriv j 2 (by decide)
        exact (h0A j).trans (by simpa [edgeSource,edgeTarget] using h)
      · have h := hpriv j 8 (by decide)
        exact (h0B j).trans (by simpa [edgeSource,edgeTarget] using h)
    · fin_cases k
      · exact Relation.ReflTransGen.refl
      · exact h0Z
      · exact h0H
      · exact h0ZZ
  have hto : ∀ c, Relation.ReflTransGen R c (.inr 0) := by
    intro c
    rcases c with ⟨j,k⟩ | k
    · fin_cases k
      · exact hA0 j
      · exact hB0 j
      · have h := hpriv j 3 (by decide)
        exact (show Relation.ReflTransGen R (.inl (j,2)) (.inl (j,0)) by
          simpa [edgeSource,edgeTarget] using h).trans (hA0 j)
      · have h := hpriv j 11 (by decide)
        exact (show Relation.ReflTransGen R (.inl (j,3)) (.inl (j,1)) by
          simpa [edgeSource,edgeTarget] using h).trans (hB0 j)
    · fin_cases k
      · exact Relation.ReflTransGen.refl
      · exact hZH.trans hH0
      · exact hH0
      · exact hZZH.trans hH0
  exact fun c t => (hto c).trans (hfrom t)

end SharedResourceRealizations
