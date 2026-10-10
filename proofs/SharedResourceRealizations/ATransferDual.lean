module
public import proofs.SharedResourceRealizations.ATransferSource

@[expose] public section

namespace SharedResourceRealizations

theorem aTransportRows_total {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (s : Species I) :
    (∑ c, aTransportRows t c s)=Sum.elim
      (fun ik => if ik.2=0 then transferNet t ik.1 else 0) (fun _ => 0) s := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,aTransportRows_private,
    aTransportRows_shared,Fin.sum_univ_succ]
  rcases s with ⟨i,k⟩ | k
  · fin_cases k <;> simp [complexes,exponents,privateExponents,
      mul_sub,mul_ite,Finset.sum_sub_distrib,transferNet]
  · fin_cases k <;> simp [complexes,exponents,privateZ]

theorem a_extended_stationary {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (t : I → I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : AExtendedCertificate p x t z q) : AStationary p x t := by
  have hd : ∀ s, sourceDerivative p x s+(∑ c, aTransportRows t c s)=0 := by
    intro s
    have h := DisguisedToricAssemblies.circulation_potential q
      (fun c => extendedComplexes z c s) hc.2.2.1
    simp_rw [hc.2.2.2] at h
    have h' : (∑ c, aTransferRows p x t c s)=0 := by
      simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        Finset.sum_const_zero,add_zero] using h
    simpa only [aTransferRows,Finset.sum_add_distrib,coefficient_source] using h'
  refine ⟨fun i => ⟨?_,?_⟩,?_,?_⟩
  · have h := hd (.inl (i,0)); rw [aTransportRows_total] at h
    simpa [literal_source_adapter] using h
  · have h := hd (.inl (i,1)); rw [aTransportRows_total] at h
    simpa [literal_source_adapter] using h
  · have h := hd (.inr 0); rw [aTransportRows_total] at h
    simpa [literal_source_adapter] using h
  · have h := hd (.inr 1); rw [aTransportRows_total] at h
    simpa [literal_source_adapter] using h

theorem a_current_evaluation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) (i : I) :
    (∑ c, ∑ k, currentH c k*aTransferRows p x t c (projectionSpecies i k))=x.A i-x.B i*x.z := by
  have he : ∀ c, (∑ k, currentH c k*aTransferRows p x t c (projectionSpecies i k))=
      ∑ k, currentH c k*(activity x c*coefficient p c (projectionSpecies i k)) := by
    intro c
    rcases c with ⟨j,l⟩ | l
    · fin_cases l <;> simp [aTransferRows,aTransportRows_private,currentH,currentUsesZ,
        projectionSpecies,complexes,exponents,privateExponents,privateZ,Fin.sum_univ_succ]
    · simp [aTransferRows,aTransportRows_shared]
  simp_rw [he]
  exact current_evaluation p x i

theorem a_reservoir_transport {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (i : I) :
    (∑ c, ∑ k, reservoirH (projectionIndex i c) k*aTransportRows t c (projectionSpecies i k))=
      transferNet t i := by
  have hrow : ∀ c, (∑ k, reservoirH (projectionIndex i c) k*aTransportRows t c (projectionSpecies i k))=
      aTransportRows t c (.inl (i,0)) := by
    intro c
    rcases c with ⟨j,l⟩ | l
    · by_cases hj : j=i
      · fin_cases l <;> norm_num [aTransportRows_private,reservoirH,projectionIndex,
          projectionSpecies,complexes,exponents,privateExponents,privateZ,Fin.sum_univ_succ,hj]
      · fin_cases l <;> norm_num [aTransportRows_private,reservoirH,projectionIndex,
          projectionSpecies,complexes,exponents,privateExponents,privateZ,Fin.sum_univ_succ,hj]
    · simp [aTransportRows_shared]
  simp_rw [hrow]
  exact aTransportRows_total t (.inl (i,0))

theorem a_reservoir_evaluation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) (i : I) (hs : AStationary p x t) :
    (∑ c, ∑ k, reservoirH (projectionIndex i c) k*aTransferRows p x t c (projectionSpecies i k))=
      2*(x.B i-p.e i*(x.B i-x.A i^2)) := by
  have ha := (hs.1 i).1
  have hb := (hs.1 i).2
  have hh := hs.2.2
  dsimp [fA] at ha
  dsimp [fB] at hb
  dsimp [fH] at hh
  simp only [aTransferRows,mul_add,Finset.sum_add_distrib,a_reservoir_transport]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [reservoir_private_row,reservoir_shared_row]
  simp [Fin.sum_univ_succ]
  linear_combination ha+hb+hh

theorem a_extended_necessary {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (t : I → I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : AExtendedCertificate p x t z q) :
    AStationary p x t ∧ ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  have hs := a_extended_stationary p x t z q hc
  refine ⟨hs,fun i => ?_⟩
  have hK := extended_arbitrary_dual (aTransferRows p x t) z q hc.1 hc.2.2.1 hc.2.2.2
    i currentH (currentP i) (current_support i)
  have hJ := extended_arbitrary_dual (aTransferRows p x t) z q hc.1 hc.2.2.1 hc.2.2.2
    i (fun c => reservoirH (projectionIndex i c)) (fun c => reservoirP (projectionIndex i c))
    (reservoir_support i)
  rw [a_current_evaluation] at hK
  rw [a_reservoir_evaluation p x t i hs] at hJ
  exact ⟨hK,by linarith⟩

end SharedResourceRealizations
