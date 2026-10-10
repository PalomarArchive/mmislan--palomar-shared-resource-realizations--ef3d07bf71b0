module
public import proofs.SharedResourceRealizations.ATransferFlux
public import proofs.SharedResourceRealizations.ATransferDual

@[expose] public section

namespace SharedResourceRealizations

theorem a_stateData_balanced {I : Type*} [Fintype I] (p : Rates I) (x : State I)
    (t : I → I → ℝ) (hs : AStationary p x t) : ABalanced (stateData p x) t := by
  refine ⟨fun i => ⟨?_,?_⟩,?_⟩
  · have h := (hs.1 i).1
    dsimp [fA] at h
    dsimp [stateData,K,J]
    linarith
  · have h := (hs.1 i).2
    dsimp [fB] at h
    dsimp [stateData,K,J]
    linarith
  · have h := hs.2.1
    dsimp [fZ] at h
    simpa [stateData,K] using (show (∑ i, (x.A i-x.B i*x.z))=p.u*x.z+2*(p.v*x.z^2)-3*x.H by linarith)

theorem a_stateData_admissible {I : Type*} [Fintype I] (p : Rates I) (x : State I)
    (t : I → I → ℝ) (hp : p.Positive) (hx : x.Positive) (hs : AStationary p x t)
    (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z) (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) :
    (stateData p x).Admissible := by
  refine ⟨fun i => ⟨(hp.1 i).1.le,(hp.1 i).2.1.le,(hp.1 i).2.2.le,
    (hx.1 i).2.le,sq_nonneg _,mul_nonneg (hx.1 i).2.le hx.2.1.le,hK i,hJ i⟩,
    mul_nonneg hp.2.1.le hx.2.1.le,mul_nonneg hp.2.2.1.le (sq_nonneg _),
    hx.2.2.le,hp.2.2.2.le,?_⟩
  have hh := hs.2.2
  dsimp [fH] at hh
  dsimp [stateData]
  linarith

theorem aTransport_diag {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (ht : ∀ i, t i i=0) (c : Complex I) : aTransport t c c=0 := by
  rcases c with ⟨i,k⟩ | k
  · by_cases hk : k=0
    · subst k
      simp [aTransport,edgeMatrix,Fintype.sum_prod_type,ite_and,ht]
    · simp [aTransport,edgeMatrix,hk,eq_comm (a:= (0 : Fin 4))]
  · simp [aTransport,edgeMatrix]

theorem a_state_flux_certificate {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) (hp : p.Positive) (hx : x.Positive)
    (ht : ∀ i j, 0 ≤ t i j) (htt : ∀ i, t i i=0) (hs : AStationary p x t)
    (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z) (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) :
    (∀ c v, 0 ≤ aFlux (stateData p x) t c v) ∧
    (∀ c, aFlux (stateData p x) t c c=0) ∧
    (∀ c, ∑ v, aFlux (stateData p x) t c v=∑ v, aFlux (stateData p x) t v c) ∧
    (∀ c s, ∑ v, aFlux (stateData p x) t c v*(complexes v s-complexes c s)=aTransferRows p x t c s) := by
  have hb := a_stateData_balanced p x t hs
  have ha := a_stateData_admissible p x t hp hx hs hK hJ
  refine ⟨?_,?_,a_flux_balanced _ t hb,?_⟩
  · intro c v
    apply add_nonneg (edgeMatrix_nonneg _ _ _ (a_edgeFlux_nonneg _ hb.2 ha) c v)
    unfold aTransport
    exact edgeMatrix_nonneg _ _ _ (fun ij : I × I => ht ij.1 ij.2) c v
  · intro c
    unfold aFlux flux
    rw [edgeMatrix_diag _ _ _ edgeSource_ne_target,aTransport_diag t htt,zero_add]
  · intro c s
    unfold aFlux
    simp only [add_mul,Finset.sum_add_distrib]
    rw [a_flux_base_drift _ hb.2 ha.2.2.2.2.2,stateData_rows]
    rfl

theorem a_finite_certificate_realizable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) (q : Complex I → Complex I → ℝ)
    (hc : (∀ c v, 0 ≤ q c v) ∧ (∀ c, q c c=0) ∧ (∀ c, ∑ v, q c v=∑ v, q v c) ∧
      (∀ c s, ∑ v, q c v*(complexes v s-complexes c s)=aTransferRows p x t c s)) :
    ARealizableAt p x t := by
  let c : Complex I ⊕ Fin 0 → Complex I := Sum.elim id Fin.elim0
  refine ⟨0,Fin.elim0,(fun u v => q (c u) (c v)),?_⟩
  refine ⟨fun u v => hc.1 _ _,fun u => hc.2.1 _,?_,?_⟩
  · intro u
    cases u with
    | inl i => simpa [c,Fintype.sum_sum_type] using hc.2.2.1 i
    | inr i => exact Fin.elim0 i
  · intro u k
    cases u with
    | inl i => simpa [c,Fintype.sum_sum_type,extendedComplexes] using hc.2.2.2 i k
    | inr i => exact Fin.elim0 i

theorem a_state_characterization {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (t : I → I → ℝ) (hp : p.Positive) (hx : x.Positive)
    (ht : ∀ i j, 0 ≤ t i j) (htt : ∀ i, t i i=0) :
    ARealizableAt p x t ↔ AStationary p x t ∧
      ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  constructor
  · rintro ⟨n,z,q,hc⟩
    exact a_extended_necessary p x t z q hc
  · rintro ⟨hs,hbudget⟩
    exact a_finite_certificate_realizable p x t _
      (a_state_flux_certificate p x t hp hx ht htt hs
        (fun i => (hbudget i).1) (fun i => (hbudget i).2))

noncomputable def transferFlux {I : Type*} (sigma : I → I → ℝ) (x : State I) (i j : I) : ℝ :=
  sigma i j*x.A i
noncomputable def aCoefficient {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sigma : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  coefficient p c s+aTransportRows sigma c s
noncomputable def aSourceDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sigma : I → I → ℝ) (x : State I) (s : Species I) : ℝ :=
  sourceDerivative p x s+∑ ij : I × I, sigma ij.1 ij.2*x.A ij.1*
    (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s)

theorem transferRows_activity {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sigma : I → I → ℝ) (x : State I) (c : Complex I) (s : Species I) :
    aTransferRows p x (transferFlux sigma x) c s=activity x c*aCoefficient p sigma c s := by
  unfold aTransferRows aCoefficient
  rcases c with ⟨i,k⟩ | k
  · rw [aTransportRows_private,aTransportRows_private]
    by_cases hk : k=0
    · subst k
      simp only [activity,Matrix.cons_val_zero,ite_true]
      rw [mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      unfold transferFlux
      ring
    · simp [hk]
  · rw [aTransportRows_shared,aTransportRows_shared]
    ring

theorem a_coefficient_source {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sigma : I → I → ℝ) (x : State I) (s : Species I) :
    (∑ c, activity x c*aCoefficient p sigma c s)=aSourceDerivative p sigma x s := by
  unfold aCoefficient aSourceDerivative
  simp only [mul_add,Finset.sum_add_distrib,coefficient_source]
  congr 1
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [aTransportRows_private,aTransportRows_shared,mul_zero,Finset.sum_const_zero,
    add_zero,Fin.sum_univ_succ]
  simp [activity,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem a_literal_witness {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sigma : I → I → ℝ) (x : State I) (hp : p.Positive) (hx : x.Positive)
    (hsi : ∀ i j, 0 ≤ sigma i j) (hdiag : ∀ i, sigma i i=0)
    (hs : AStationary p x (transferFlux sigma x))
    (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z) (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) :
    ∃ l : Complex I → Complex I → ℝ,
      (∀ c v, 0 ≤ l c v) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ v, l c v*activity x c=∑ v, l v c*activity x v) ∧
      (∀ y, auxiliaryDerivative l y=aSourceDerivative p sigma y) := by
  let q := aFlux (stateData p x) (transferFlux sigma x)
  have hc := a_state_flux_certificate p x (transferFlux sigma x) hp hx
    (fun i j => mul_nonneg (hsi i j) (hx.1 i).1.le)
    (fun i => by simp [transferFlux,hdiag i]) hs hK hJ
  have hd : ∀ c s, ∑ v, q c v*(complexes v s-complexes c s)=activity x c*aCoefficient p sigma c s := by
    intro c s
    rw [hc.2.2.2,transferRows_activity]
  have hr := DisguisedToricAssemblies.reconstruct_rates complexes (aCoefficient p sigma)
    (activity x) q (activity_positive x hx) hc.1 hc.2.2.1 hd
  refine ⟨(fun c v => q c v/activity x c),hr.1,?_,hr.2.2.1,?_⟩
  · intro c
    change aFlux (stateData p x) (transferFlux sigma x) c c/activity x c=0
    rw [hc.2.1,zero_div]
  · intro y
    funext s
    unfold auxiliaryDerivative
    simp_rw [← activity_monomial]
    change (∑ c, ∑ v, (q c v/activity x c)*activity y c*(complexes v s-complexes c s))=_
    rw [rates_field_eq complexes (aCoefficient p sigma) (activity x) q (activity_positive x hx) hd,
      a_coefficient_source]

end SharedResourceRealizations
