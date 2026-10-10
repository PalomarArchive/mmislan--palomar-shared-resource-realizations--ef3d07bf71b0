module
public import proofs.SharedResourceRealizations.ABTransferCriterion

@[expose] public section

namespace SharedResourceRealizations

theorem circulation_quadratic_identity {C : Type*} [Fintype C]
    (q : C → C → ℝ) (L : C → ℝ)
    (hb : ∀ c, ∑ t, q c t=∑ t, q t c) :
    (∑ c, ∑ t, q c t*L c*(L t-L c))=
      -(1/2:ℝ)*(∑ c, ∑ t, q c t*(L t-L c)^2) := by
  have h := DisguisedToricAssemblies.circulation_potential q (fun c => L c^2) hb
  have he : ∀ c t, q c t*L c*(L t-L c)=
      -(1/2:ℝ)*(q c t*(L t-L c)^2)+(1/2:ℝ)*(q c t*(L t^2-L c^2)) := by
    intro c t
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [h]
  ring

theorem ab_coefficient_annihilator_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ) (ell : Species I → ℝ)
    (h : ∀ c, ∑ s, ell s*abCoefficient p sa sb c s=0) : ell=0 := by
  have hz := h (.inr 1)
  have hzz := h (.inr 3)
  simp [abCoefficient,aCoefficient,aTransportRows_shared,bTransportRows_shared,
    coefficient,Fintype.sum_sum_type,Fin.sum_univ_succ] at hz hzz
  have h1 : ell (.inr 1)=ell (.inr 0) := by nlinarith [hp.2.1]
  have h2 : ell (.inr 1)=2*ell (.inr 0) := by nlinarith [hp.2.2.1]
  have hzero : ell (.inr 0)=0 ∧ ell (.inr 1)=0 := by constructor <;> linarith
  funext s
  rcases s with ⟨i,k⟩ | k
  · have ha := h (.inl (i,3))
    have hbz := h (.inl (i,2))
    simp [abCoefficient,aCoefficient,aTransportRows_private,bTransportRows_private,
      coefficient,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,hzero.1] at ha hbz
    have he : p.e i ≠ 0 := (hp.1 i).2.2.ne'
    have hm : p.e i*ell (.inl (i,0))=0 := by linear_combination -ha-p.e i*hbz
    have hA := (mul_eq_zero.mp hm).resolve_left he
    fin_cases k
    · exact hA
    · change ell (.inl (i,1))=0
      linarith
  · fin_cases k
    · exact hzero.1
    · exact hzero.2

end SharedResourceRealizations
