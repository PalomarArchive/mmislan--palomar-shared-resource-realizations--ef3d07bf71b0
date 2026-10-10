module
public import proofs.SharedResourceRealizations.ATransferCriterion
public import proofs.SharedResourceRealizations.BCurrentObstruction

@[expose] public section

namespace SharedResourceRealizations

noncomputable def bTransport {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) : Complex I → Complex I → ℝ :=
  edgeMatrix (fun ij : I × I => .inl (ij.1,1)) (fun ij => .inl (ij.2,1)) (fun ij => t ij.1 ij.2)
noncomputable def bTransportRows {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  ∑ v, bTransport t c v*(complexes v s-complexes c s)
theorem bTransport_out {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) :
    (∑ v, bTransport t c v)=Sum.elim (fun ik => if ik.2=1 then ∑ j, t ik.1 j else 0) (fun _ => 0) c := by
  unfold bTransport
  rw [edgeMatrix_out]
  rcases c with ⟨i,k⟩ | k
  · by_cases hk : k=1
    · subst k
      simp [Fintype.sum_prod_type]
    · simp [hk,eq_comm (a:= (1 : Fin 4))]
  · simp
theorem bTransport_in {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) :
    (∑ v, bTransport t v c)=Sum.elim (fun ik => if ik.2=1 then ∑ j, t j ik.1 else 0) (fun _ => 0) c := by
  unfold bTransport
  rw [edgeMatrix_in]
  rcases c with ⟨i,k⟩ | k
  · by_cases hk : k=1
    · subst k
      simp [Fintype.sum_prod_type]
    · simp [hk,eq_comm (a:= (1 : Fin 4))]
  · simp

theorem bTransportRows_private {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (i : I) (k : Fin 4) (s : Species I) :
    bTransportRows t (.inl (i,k)) s=
      if k=1 then ∑ j, t i j*(complexes (.inl (j,1)) s-complexes (.inl (i,1)) s) else 0 := by
  unfold bTransportRows bTransport
  rw [edgeMatrix_drift]
  by_cases hk : k=1
  · subst k
    simp [Fintype.sum_prod_type]
  · simp [hk,eq_comm (a:= (1 : Fin 4))]
theorem bTransportRows_shared {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (k : Fin 4) (s : Species I) : bTransportRows t (.inr k) s=0 := by
  unfold bTransportRows bTransport
  rw [edgeMatrix_drift]
  simp


noncomputable def abTransferRows {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  activity x c*coefficient p c s+aTransportRows ta c s+bTransportRows tb c s
def ABStationary {I : Type*} [Fintype I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) : Prop :=
  (∀ i, fA p x i+transferNet ta i=0 ∧ fB p x i+transferNet tb i=0) ∧ fZ p x=0 ∧ fH p x=0
def ABExtendedCertificate {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ) : Prop :=
  (∀ c v, 0 ≤ q c v) ∧ (∀ c, q c c=0) ∧ (∀ c, ∑ v, q c v=∑ v, q v c) ∧
  (∀ c s, ∑ v, q c v*(extendedComplexes z v s-extendedComplexes z c s)=
    Sum.elim (abTransferRows p x ta tb) (fun _ _ => 0) c s)
def ABRealizableAt {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    ∃ q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ, ABExtendedCertificate p x ta tb z q

noncomputable def bTransferFlux {I : Type*} (sigma : I → I → ℝ) (x : State I) (i j : I) : ℝ :=
  sigma i j*x.B i

end SharedResourceRealizations
