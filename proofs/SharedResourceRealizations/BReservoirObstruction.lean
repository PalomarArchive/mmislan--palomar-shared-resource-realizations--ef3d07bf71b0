module
public import proofs.SharedResourceRealizations.ReservoirPeak
public import proofs.SharedResourceRealizations.ABTransferSource

@[expose] public section

namespace SharedResourceRealizations

noncomputable def reservoirWeight {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (c : Complex I) : ℝ :=
  complexes c (.inl (i,0))+∑ j, complexes c (.inl (j,1))

theorem reservoirWeight_B {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    reservoirWeight i (.inl (i,1))=1 := by
  simp [reservoirWeight,complexes,exponents,privateExponents]
theorem reservoirWeight_T {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    reservoirWeight i (.inl (i,3))=2 := by
  simp [reservoirWeight,complexes,exponents,privateExponents]
theorem reservoirWeight_max {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (c : Complex I) (hc : c ≠ .inl (i,3)) : reservoirWeight i c ≤ 1 := by
  rcases c with ⟨j,k⟩ | k
  · by_cases h : j=i
    · subst j
      fin_cases k <;> simp_all [reservoirWeight,complexes,exponents,privateExponents]
    · fin_cases k <;> simp [reservoirWeight,complexes,exponents,privateExponents,h]
  · simp [reservoirWeight,complexes,exponents]

theorem reservoirWeight_drift {I : Type*} [Fintype I] [DecidableEq I]
    (q : Complex I → Complex I → ℝ) (rows : Complex I → Species I → ℝ)
    (hd : ∀ c s, ∑ t, q c t*(complexes t s-complexes c s)=rows c s)
    (i : I) (c : Complex I) :
    (∑ t, q c t*(reservoirWeight i t-reservoirWeight i c))=
      rows c (.inl (i,0))+∑ j, rows c (.inl (j,1)) := by
  have he : ∀ t, q c t*(reservoirWeight i t-reservoirWeight i c)=
      q c t*(complexes t (.inl (i,0))-complexes c (.inl (i,0)))+
        ∑ j, q c t*(complexes t (.inl (j,1))-complexes c (.inl (j,1))) := by
    intro t
    unfold reservoirWeight
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_comm,hd]
  simp_rw [hd]

theorem ab_reservoir_rows {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (i : I) :
    (abTransferRows p x ta tb (.inl (i,1)) (.inl (i,0))+
      ∑ j, abTransferRows p x ta tb (.inl (i,1)) (.inl (j,1)))=(p.e i-1)*x.B i ∧
    (abTransferRows p x ta tb (.inl (i,3)) (.inl (i,0))+
      ∑ j, abTransferRows p x ta tb (.inl (i,3)) (.inl (j,1)))=-p.e i*x.A i^2 := by
  have ht : (∑ j, bTransportRows tb (.inl (i,1)) (.inl (j,1)))=0 := by
    simp only [bTransportRows_private,ite_true]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.mul_sum]
    simp [complexes,exponents,privateExponents,Finset.sum_sub_distrib]
  constructor
  · simp only [abTransferRows,Finset.sum_add_distrib]
    rw [ht]
    simp [aTransportRows_private,bTransportRows_private,activity,coefficient,
      complexes,exponents,privateExponents]
    ring
  · simp [abTransferRows,aTransportRows_private,bTransportRows_private,activity,coefficient]
    ring

theorem ab_source_reservoir {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ)
    (q : Complex I → Complex I → ℝ)
    (hq : BalancedRows complexes (abTransferRows p x ta tb) q) :
    ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  intro i
  have h := reservoir_peak q (reservoirWeight i) (.inl (i,1)) (.inl (i,3))
    (by simp) hq.1 hq.2.1 (reservoirWeight_B i) (reservoirWeight_T i)
    (reservoirWeight_max i)
  rw [reservoirWeight_drift q _ hq.2.2,reservoirWeight_drift q _ hq.2.2] at h
  rw [(ab_reservoir_rows p x ta tb i).1,(ab_reservoir_rows p x ta tb i).2] at h
  nlinarith

/-- The reservoir inequality is necessary with simultaneous A/B transfer and
arbitrary finite nonnegative-integer auxiliary complexes. -/
theorem ab_extended_reservoir {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ)
    (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : ABExtendedCertificate p x ta tb z q) :
    ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  obtain ⟨r,hr⟩ := source_reduction complexes (abTransferRows p x ta tb)
    (fun j s => (z j s : ℝ)) q ⟨hc.1,hc.2.2.1,hc.2.2.2⟩
  exact ab_source_reservoir p x ta tb r hr

end SharedResourceRealizations
