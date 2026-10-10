module
public import proofs.SharedResourceRealizations.CurrentDual

@[expose] public section

namespace SharedResourceRealizations

noncomputable def bTransferRows {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) : Complex I → Species I → ℝ
  | .inl (i,k), s => activity x (.inl (i,k))*coefficient p (.inl (i,k)) s+
      if k=1 then ∑ j, t i j*(complexes (.inl (j,1)) s-complexes (.inl (i,1)) s) else 0
  | .inr k, s => activity x (.inr k)*coefficient p (.inr k) s

theorem bTransfer_current_evaluation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) (i : I) :
    (∑ c, ∑ k, currentH c k*bTransferRows p x t c (projectionSpecies i k))=
      x.A i-x.B i*x.z := by
  have he : ∀ c, (∑ k, currentH c k*bTransferRows p x t c (projectionSpecies i k))=
      ∑ k, currentH c k*(activity x c*coefficient p c (projectionSpecies i k)) := by
    intro c
    rcases c with ⟨j,l⟩ | l
    · fin_cases l <;> simp [bTransferRows,currentH,currentUsesZ,projectionSpecies,
        complexes,exponents,privateZ,Fin.sum_univ_succ]
    · rfl
  simp_rw [he]
  exact current_evaluation p x i

/-- The current obstruction survives arbitrary directed B-transfer and arbitrary
finite additional complexes. No equilibrium or positivity premise is needed. -/
theorem bTransfer_current_nonneg {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (t : I → I → ℝ)
    (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hq : ∀ c v, 0 ≤ q c v)
    (hb : ∀ c, ∑ v, q c v=∑ v, q v c)
    (hd : ∀ c s, ∑ v, q c v*
      ((Sum.elim complexes (fun j s => (z j s : ℝ)) v) s-
       (Sum.elim complexes (fun j s => (z j s : ℝ)) c) s)=
      Sum.elim (bTransferRows p x t) (fun _ _ => 0) c s) :
    ∀ i, 0 ≤ x.A i-x.B i*x.z := by
  intro i
  obtain ⟨H,Q,hHQ,hslack⟩ := DisguisedToricAssemblies.complete_supports
    (projected i) currentH (currentP i) (fun j k => (z j (projectionSpecies i k) : ℝ))
    (current_support i)
  have hslack' : ∀ c v, 0 ≤ (∑ k, H c k*
      ((Sum.elim complexes (fun j s => (z j s : ℝ)) v) (projectionSpecies i k)-
       (Sum.elim complexes (fun j s => (z j s : ℝ)) c) (projectionSpecies i k)))+Q v-Q c := by
    intro c v
    have hs0 := hslack c v
    cases c <;> cases v <;>
      simpa only [Sum.elim_inl,Sum.elim_inr,projected] using hs0
  have hn := DisguisedToricAssemblies.supporting_dual_nonneg q
    (fun c k => (Sum.elim complexes (fun j s => (z j s : ℝ)) c) (projectionSpecies i k)) H
    (fun c k => (Sum.elim (bTransferRows p x t) (fun _ _ => 0) c) (projectionSpecies i k)) Q
    hq hb (fun c k => hd c (projectionSpecies i k)) hslack'
  have hh : ∀ c, H (.inl c)=currentH c := fun c => (hHQ c).1
  have h : 0 ≤ ∑ c, ∑ k, currentH c k*bTransferRows p x t c (projectionSpecies i k) := by
    simpa [Fintype.sum_sum_type,hh] using hn
  rwa [bTransfer_current_evaluation] at h

noncomputable def bCounterRates : Rates (Fin 2) :=
  ⟨![3/2,7467/2500],![1/10,783/5000],![1,1/100],1/20,1/90,3⟩
noncomputable def bCounterState : State (Fin 2) :=
  ⟨![1,11/5],![1/2,1/2],3,1/20⟩
noncomputable def bCounterFlux : Fin 2 → Fin 2 → ℝ := ![![0,1/10],![1/2,0]]

theorem bCounter_positive : bCounterRates.Positive ∧ bCounterState.Positive := by
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num [bCounterRates]
    · norm_num [bCounterRates]
    · norm_num [bCounterRates]
    · norm_num [bCounterRates]
  · refine ⟨?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num [bCounterState]
    · norm_num [bCounterState]
    · norm_num [bCounterState]

theorem bCounter_stationary :
    (∀ i, fA bCounterRates bCounterState i=0 ∧
      fB bCounterRates bCounterState i+(∑ j, bCounterFlux j i)-(∑ j, bCounterFlux i j)=0) ∧
    fZ bCounterRates bCounterState=0 ∧ fH bCounterRates bCounterState=0 := by
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [fA,fB,bCounterRates,bCounterState,bCounterFlux,Fin.sum_univ_succ]
  · norm_num [fZ,bCounterRates,bCounterState,Fin.sum_univ_succ]
  · norm_num [fH,bCounterRates,bCounterState]

theorem bCounter_relaxed_current_budget :
    (∀ i, 0 ≤ bCounterState.A i-bCounterState.B i*bCounterState.z+∑ j, bCounterFlux j i) ∧
    0 < ∑ i, (bCounterState.A i-bCounterState.B i*bCounterState.z) := by
  constructor
  · intro i; fin_cases i <;> norm_num [bCounterState,bCounterFlux,Fin.sum_univ_succ]
  · norm_num [bCounterState,Fin.sum_univ_succ]

theorem bCounter_current_negative : bCounterState.A 0-bCounterState.B 0*bCounterState.z < 0 := by
  norm_num [bCounterState]

def BExtendedCertificate {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (t : I → I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ) : Prop :=
  (∀ c v, 0 ≤ q c v) ∧ (∀ c, ∑ v, q c v=∑ v, q v c) ∧
    (∀ c s, ∑ v, q c v*((Sum.elim complexes (fun j s => (z j s : ℝ)) v) s-
      (Sum.elim complexes (fun j s => (z j s : ℝ)) c) s)=
      Sum.elim (bTransferRows p x t) (fun _ _ => 0) c s)

theorem bCounter_no_extended_certificate {n : ℕ} (z : Fin n → Species (Fin 2) → ℕ)
    (q : (Complex (Fin 2) ⊕ Fin n) → (Complex (Fin 2) ⊕ Fin n) → ℝ) :
    ¬ BExtendedCertificate bCounterRates bCounterState bCounterFlux z q := by
  intro hc
  have h := bTransfer_current_nonneg bCounterRates bCounterState bCounterFlux z q hc.1 hc.2.1 hc.2.2 0
  linarith [bCounter_current_negative]

end SharedResourceRealizations
