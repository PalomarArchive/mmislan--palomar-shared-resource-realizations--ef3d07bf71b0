module
public import proofs.SharedResourceRealizations.BReservoirObstruction

@[expose] public section

namespace SharedResourceRealizations

theorem bTransportRows_total {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (s : Species I) :
    (∑ c, bTransportRows t c s)=Sum.elim
      (fun ik => if ik.2=1 then transferNet t ik.1 else 0) (fun _ => 0) s := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,bTransportRows_private,
    bTransportRows_shared,Fin.sum_univ_succ]
  rcases s with ⟨i,k⟩ | k
  · fin_cases k <;> simp [complexes,exponents,privateExponents,
      mul_sub,mul_ite,Finset.sum_sub_distrib,transferNet]
  · fin_cases k <;> simp [complexes,exponents,privateZ]

theorem ab_extended_stationary {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : ABExtendedCertificate p x ta tb z q) : ABStationary p x ta tb := by
  have hd : ∀ s, sourceDerivative p x s+(∑ c, aTransportRows ta c s)+(∑ c, bTransportRows tb c s)=0 := by
    intro s
    have h := DisguisedToricAssemblies.circulation_potential q
      (fun c => extendedComplexes z c s) hc.2.2.1
    simp_rw [hc.2.2.2] at h
    have h' : (∑ c, abTransferRows p x ta tb c s)=0 := by
      simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        Finset.sum_const_zero,add_zero] using h
    simpa only [abTransferRows,Finset.sum_add_distrib,coefficient_source] using h'
  refine ⟨fun i => ⟨?_,?_⟩,?_,?_⟩
  · have h := hd (.inl (i,0)); rw [aTransportRows_total,bTransportRows_total] at h
    simpa [literal_source_adapter] using h
  · have h := hd (.inl (i,1)); rw [aTransportRows_total,bTransportRows_total] at h
    simpa [literal_source_adapter] using h
  · have h := hd (.inr 0); rw [aTransportRows_total,bTransportRows_total] at h
    simpa [literal_source_adapter] using h
  · have h := hd (.inr 1); rw [aTransportRows_total,bTransportRows_total] at h
    simpa [literal_source_adapter] using h

theorem ab_current_evaluation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (i : I) :
    (∑ c, ∑ k, currentH c k*abTransferRows p x ta tb c (projectionSpecies i k))=x.A i-x.B i*x.z := by
  have he : ∀ c, (∑ k, currentH c k*abTransferRows p x ta tb c (projectionSpecies i k))=
      ∑ k, currentH c k*(activity x c*coefficient p c (projectionSpecies i k)) := by
    intro c
    rcases c with ⟨j,l⟩ | l
    · fin_cases l <;> simp [abTransferRows,aTransportRows_private,bTransportRows_private,
        currentH,currentUsesZ,projectionSpecies,complexes,exponents,privateExponents,privateZ,
        Fin.sum_univ_succ]
    · simp [abTransferRows,aTransportRows_shared,bTransportRows_shared]
  simp_rw [he]
  exact current_evaluation p x i

theorem ab_extended_necessary {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : ABExtendedCertificate p x ta tb z q) :
    ABStationary p x ta tb ∧ ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  refine ⟨ab_extended_stationary p x ta tb z q hc,fun i => ⟨?_,ab_extended_reservoir p x ta tb z q hc i⟩⟩
  have hK := extended_arbitrary_dual (abTransferRows p x ta tb) z q hc.1 hc.2.2.1 hc.2.2.2
    i currentH (currentP i) (current_support i)
  simpa only [ab_current_evaluation] using hK

end SharedResourceRealizations
