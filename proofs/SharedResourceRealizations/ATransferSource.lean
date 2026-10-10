module
public import proofs.SharedResourceRealizations.LiteralWitness

@[expose] public section

namespace SharedResourceRealizations

noncomputable def transferNet {I : Type*} [Fintype I] (t : I → I → ℝ) (i : I) : ℝ :=
  (∑ j, t j i)-(∑ j, t i j)
theorem transferNet_sum {I : Type*} [Fintype I] (t : I → I → ℝ) :
    (∑ i, transferNet t i)=0 := by
  unfold transferNet
  rw [Finset.sum_sub_distrib,Finset.sum_comm]
  exact sub_self _
noncomputable def aTransport {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) : Complex I → Complex I → ℝ :=
  edgeMatrix (fun ij : I × I => .inl (ij.1,0)) (fun ij => .inl (ij.2,0)) (fun ij => t ij.1 ij.2)
noncomputable def aTransportRows {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  ∑ v, aTransport t c v*(complexes v s-complexes c s)
noncomputable def aTransferRows {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  activity x c*coefficient p c s+aTransportRows t c s
def AStationary {I : Type*} [Fintype I] (p : Rates I) (x : State I) (t : I → I → ℝ) : Prop :=
  (∀ i, fA p x i+transferNet t i=0 ∧ fB p x i=0) ∧ fZ p x=0 ∧ fH p x=0
def AExtendedCertificate {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (t : I → I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ) : Prop :=
  (∀ c v, 0 ≤ q c v) ∧ (∀ c, q c c=0) ∧ (∀ c, ∑ v, q c v=∑ v, q v c) ∧
  (∀ c s, ∑ v, q c v*(extendedComplexes z v s-extendedComplexes z c s)=
    Sum.elim (aTransferRows p x t) (fun _ _ => 0) c s)
def ARealizableAt {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    ∃ q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ, AExtendedCertificate p x t z q

theorem aTransport_out {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) :
    (∑ v, aTransport t c v)=Sum.elim (fun ik => if ik.2=0 then ∑ j, t ik.1 j else 0) (fun _ => 0) c := by
  unfold aTransport
  rw [edgeMatrix_out]
  rcases c with ⟨i,k⟩ | k
  · by_cases hk : k=0
    · subst k
      simp [Fintype.sum_prod_type]
    · simp [hk,eq_comm (a:= (0 : Fin 4))]
  · simp
theorem aTransport_in {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) :
    (∑ v, aTransport t v c)=Sum.elim (fun ik => if ik.2=0 then ∑ j, t j ik.1 else 0) (fun _ => 0) c := by
  unfold aTransport
  rw [edgeMatrix_in]
  rcases c with ⟨i,k⟩ | k
  · by_cases hk : k=0
    · subst k
      simp [Fintype.sum_prod_type]
    · simp [hk,eq_comm (a:= (0 : Fin 4))]
  · simp

theorem aTransportRows_private {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (i : I) (k : Fin 4) (s : Species I) :
    aTransportRows t (.inl (i,k)) s=
      if k=0 then ∑ j, t i j*(complexes (.inl (j,0)) s-complexes (.inl (i,0)) s) else 0 := by
  unfold aTransportRows aTransport
  rw [edgeMatrix_drift]
  by_cases hk : k=0
  · subst k
    simp [Fintype.sum_prod_type]
  · simp [hk,eq_comm (a:= (0 : Fin 4))]
theorem aTransportRows_shared {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (k : Fin 4) (s : Species I) : aTransportRows t (.inr k) s=0 := by
  unfold aTransportRows aTransport
  rw [edgeMatrix_drift]
  simp

theorem extended_arbitrary_dual {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (rows : Complex I → Species I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hn : ∀ c v, 0 ≤ q c v) (hb : ∀ c, ∑ v, q c v=∑ v, q v c)
    (hd : ∀ c s, ∑ v, q c v*(extendedComplexes z v s-extendedComplexes z c s)=
      Sum.elim rows (fun _ _ => 0) c s)
    (i : I) (h : Complex I → Fin 4 → ℝ) (P : Complex I → ℝ)
    (hs : ∀ c v, 0 ≤ (∑ k, h c k*(projected i v k-projected i c k))+P v-P c) :
    0 ≤ ∑ c, ∑ k, h c k*rows c (projectionSpecies i k) := by
  obtain ⟨H,Q,hHQ,hslack⟩ := DisguisedToricAssemblies.complete_supports
    (projected i) h P (fun j k => (z j (projectionSpecies i k) : ℝ)) hs
  have hslack' : ∀ c v, 0 ≤ (∑ k, H c k*
      (extendedComplexes z v (projectionSpecies i k)-extendedComplexes z c (projectionSpecies i k)))+Q v-Q c := by
    intro c v
    have hh := hslack c v
    cases c <;> cases v <;>
      simpa only [Sum.elim_inl,Sum.elim_inr,extendedComplexes,projected] using hh
  have hn' := DisguisedToricAssemblies.supporting_dual_nonneg q
    (fun c k => extendedComplexes z c (projectionSpecies i k)) H
    (fun c k => Sum.elim rows (fun _ _ => 0) c (projectionSpecies i k)) Q hn hb
    (fun c k => hd c (projectionSpecies i k)) hslack'
  have hh : ∀ c, H (.inl c)=h c := fun c => (hHQ c).1
  simpa [Fintype.sum_sum_type,hh] using hn'

end SharedResourceRealizations
