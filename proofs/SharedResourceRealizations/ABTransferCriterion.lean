module
public import proofs.SharedResourceRealizations.ABTransferFlux
public import proofs.SharedResourceRealizations.ABTransferDual

@[expose] public section

namespace SharedResourceRealizations

theorem ab_finite_certificate_realizable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (q : Complex I → Complex I → ℝ)
    (hc : (∀ c v, 0 ≤ q c v) ∧ (∀ c, q c c=0) ∧ (∀ c, ∑ v, q c v=∑ v, q v c) ∧
      (∀ c s, ∑ v, q c v*(complexes v s-complexes c s)=abTransferRows p x ta tb c s)) :
    ABRealizableAt p x ta tb := by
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

theorem ab_state_characterization {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (hp : p.Positive) (hx : x.Positive)
    (hta : ∀ i j, 0 ≤ ta i j) (htb : ∀ i j, 0 ≤ tb i j)
    (hda : ∀ i, ta i i=0) (hdb : ∀ i, tb i i=0) :
    ABRealizableAt p x ta tb ↔ ABStationary p x ta tb ∧
      ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  constructor
  · rintro ⟨n,z,q,hc⟩
    exact ab_extended_necessary p x ta tb z q hc
  · rintro ⟨hs,hbudget⟩
    exact ab_finite_certificate_realizable p x ta tb _
      (ab_state_flux_certificate p x ta tb hp hx hta htb hda hdb hs
        (fun i => (hbudget i).1) (fun i => (hbudget i).2))

noncomputable def abCoefficient {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  aCoefficient p sa c s+bTransportRows sb c s
noncomputable def abSourceDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (s : Species I) : ℝ :=
  aSourceDerivative p sa x s+∑ ij : I × I, sb ij.1 ij.2*x.B ij.1*
    (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s)

theorem bTransportRows_activity {I : Type*} [Fintype I] [DecidableEq I]
    (sigma : I → I → ℝ) (x : State I) (c : Complex I) (s : Species I) :
    bTransportRows (bTransferFlux sigma x) c s=activity x c*bTransportRows sigma c s := by
  rcases c with ⟨i,k⟩ | k
  · rw [bTransportRows_private,bTransportRows_private]
    by_cases hk : k=1
    · subst k
      simp only [activity,Matrix.cons_val_one,Matrix.cons_val_zero,ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold bTransferFlux
      ring
    · simp [hk]
  · rw [bTransportRows_shared,bTransportRows_shared,mul_zero]

theorem ab_transferRows_activity {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (c : Complex I) (s : Species I) :
    abTransferRows p x (transferFlux sa x) (bTransferFlux sb x) c s=activity x c*abCoefficient p sa sb c s := by
  change aTransferRows p x (transferFlux sa x) c s+bTransportRows (bTransferFlux sb x) c s=_
  rw [transferRows_activity,bTransportRows_activity]
  unfold abCoefficient
  ring

theorem ab_coefficient_source {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (s : Species I) :
    (∑ c, activity x c*abCoefficient p sa sb c s)=abSourceDerivative p sa sb x s := by
  unfold abCoefficient abSourceDerivative
  simp only [mul_add,Finset.sum_add_distrib,a_coefficient_source]
  congr 1
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [bTransportRows_private,bTransportRows_shared,mul_zero,Finset.sum_const_zero,
    add_zero,Fin.sum_univ_succ]
  simp [activity,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ab_literal_witness {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (hp : p.Positive) (hx : x.Positive)
    (hsa : ∀ i j, 0 ≤ sa i j) (hsb : ∀ i j, 0 ≤ sb i j)
    (hda : ∀ i, sa i i=0) (hdb : ∀ i, sb i i=0)
    (hs : ABStationary p x (transferFlux sa x) (bTransferFlux sb x))
    (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z) (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) :
    ∃ l : Complex I → Complex I → ℝ,
      (∀ c v, 0 ≤ l c v) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ v, l c v*activity x c=∑ v, l v c*activity x v) ∧
      (∀ y, auxiliaryDerivative l y=abSourceDerivative p sa sb y) := by
  let q := abFlux (stateData p x) (transferFlux sa x) (bTransferFlux sb x)
  have hc := ab_state_flux_certificate p x (transferFlux sa x) (bTransferFlux sb x) hp hx
    (fun i j => mul_nonneg (hsa i j) (hx.1 i).1.le)
    (fun i j => mul_nonneg (hsb i j) (hx.1 i).2.le)
    (fun i => by simp [transferFlux,hda i]) (fun i => by simp [bTransferFlux,hdb i]) hs hK hJ
  have hd : ∀ c s, ∑ v, q c v*(complexes v s-complexes c s)=activity x c*abCoefficient p sa sb c s := by
    intro c s
    rw [hc.2.2.2,ab_transferRows_activity]
  have hr := DisguisedToricAssemblies.reconstruct_rates complexes (abCoefficient p sa sb)
    (activity x) q (activity_positive x hx) hc.1 hc.2.2.1 hd
  refine ⟨(fun c v => q c v/activity x c),hr.1,?_,hr.2.2.1,?_⟩
  · intro c
    change abFlux (stateData p x) (transferFlux sa x) (bTransferFlux sb x) c c/activity x c=0
    rw [hc.2.1,zero_div]
  · intro y
    funext s
    unfold auxiliaryDerivative
    simp_rw [← activity_monomial]
    change (∑ c, ∑ v, (q c v/activity x c)*activity y c*(complexes v s-complexes c s))=_
    rw [rates_field_eq complexes (abCoefficient p sa sb) (activity x) q (activity_positive x hx) hd,
      ab_coefficient_source]

end SharedResourceRealizations
