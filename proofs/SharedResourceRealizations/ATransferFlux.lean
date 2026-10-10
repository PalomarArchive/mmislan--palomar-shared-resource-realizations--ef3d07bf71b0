module
public import proofs.SharedResourceRealizations.ATransferSource

@[expose] public section

namespace SharedResourceRealizations

def ABalanced {I : Type*} [Fintype I] (r : FluxData I) (t : I → I → ℝ) : Prop :=
  (∀ i, r.a i+transferNet t i=r.w i+2*K r i-2*J r i ∧
    r.b i=r.B i-K r i+J r i) ∧ (∑ i, K r i)=r.U+2*r.V-3*r.H
noncomputable def aFlux {I : Type*} [Fintype I] [DecidableEq I]
    (r : FluxData I) (t : I → I → ℝ) (c v : Complex I) : ℝ := flux r c v+aTransport t c v

theorem a_edgeFlux_nonneg {I : Type*} [Fintype I] (r : FluxData I)
    (hs : (∑ i, K r i)=r.U+2*r.V-3*r.H) (ha : r.Admissible) : ∀ t, 0 ≤ edgeFlux r t := by
  have htV : tau r ≤ r.V := by
    apply max_le
    · exact ha.2.2.1
    · linarith [ha.2.2.2.1]
  have htK : tau r ≤ ∑ i, K r i := by
    apply max_le
    · exact Finset.sum_nonneg (fun i _ => (ha.1 i).2.2.2.2.2.2.1)
    · rw [hs]
      nlinarith [ha.2.2.2.2.2,ha.2.2.2.1, mul_nonneg ha.2.2.2.2.1 ha.2.2.2.1]
  have htH : 0 ≤ 3*r.H-2*r.V+2*tau r := by
    dsimp [tau]; linarith [le_max_right (0:ℝ) (r.V-3/2*r.H)]
  have ht : 0 ≤ tau r := le_max_left _ _
  intro t
  rcases t with ⟨i,k⟩ | k
  · obtain ⟨haa,hbb,he,hB,hT,hw,hK,hJ⟩ := ha.1 i
    have hp : jp r i ≤ r.e i*r.B i := by
      apply max_le
      · dsimp [J]; nlinarith [mul_nonneg he hT]
      · exact mul_nonneg he hB
    have hpb : jp r i ≤ r.B i := max_le hJ hB
    have hjp : 0 ≤ jp r i := le_max_right _ _
    have hjm : 0 ≤ jm r i := le_max_right _ _
    fin_cases k <;> simp [edgeFlux] <;> nlinarith [mul_nonneg he hT]
  · fin_cases k <;> simp [edgeFlux] <;> linarith [ha.2.1,ha.2.2.1]

theorem a_flux_balanced {I : Type*} [Fintype I] [DecidableEq I] (r : FluxData I)
    (t : I → I → ℝ) (hb : ABalanced r t) : ∀ c, ∑ j, aFlux r t c j = ∑ j, aFlux r t j c := by
  intro c
  unfold aFlux
  simp only [Finset.sum_add_distrib]
  rw [aTransport_out,aTransport_in]
  unfold flux
  rw [edgeMatrix_out,edgeMatrix_in]
  rcases c with ⟨i,k⟩ | k
  · have hj := DisguisedToricAssemblies.positive_part_difference (J r i)
    have he : r.e i*r.B i-r.e i*r.T i=J r i := by dsimp [J]; ring
    obtain ⟨haa,hbb⟩ := hb.1 i
    dsimp [transferNet] at haa
    fin_cases k <;> simp [edgeFlux,edgeSource,edgeTarget,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib] <;>
      dsimp [jp,jm] at * <;> linarith
  · have hj : (∑ i, (jp r i-jm r i)) = ∑ i, J r i := by
      apply Finset.sum_congr rfl
      intro i _
      exact DisguisedToricAssemblies.positive_part_difference (J r i)
    have hh : (∑ i, (r.a i+r.b i)) = ∑ i, (r.w i+K r i+r.B i-J r i) := by
      have hh' : (∑ i, (r.a i+r.b i+transferNet t i)) =
          ∑ i, (r.w i+K r i+r.B i-J r i) := by
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨h1,h2⟩ := hb.1 i
        linarith
      simpa only [Finset.sum_add_distrib,transferNet_sum,add_zero] using hh'
    fin_cases k <;> simp [edgeFlux,edgeSource,edgeTarget,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib] <;>
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hj hh <;> linarith [hb.2]

set_option maxHeartbeats 800000 in
theorem a_flux_base_drift {I : Type*} [Fintype I] [DecidableEq I] (r : FluxData I)
    (hs : (∑ i, K r i)=r.U+2*r.V-3*r.H) (hh : r.U+r.V=(2+r.d)*r.H) :
    ∀ c s, ∑ t, flux r c t*(complexes t s-complexes c s) = weightedRows r c s := by
  intro c s
  unfold flux
  rw [edgeMatrix_drift]
  rcases c with ⟨i,k⟩ | k <;> rcases s with ⟨j,l⟩ | l
  · by_cases h : i=j
    · subst j
      fin_cases k <;> fin_cases l <;>
        simp [edgeFlux,edgeSource,edgeTarget,weightedRows,complexes,exponents,
          privateExponents,privateZ,sharedExponents,Fintype.sum_sum_type,
          Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib,K] <;> ring
    · fin_cases k <;> fin_cases l <;>
        simp [edgeFlux,edgeSource,edgeTarget,weightedRows,complexes,exponents,
          privateExponents,privateZ,sharedExponents,Fintype.sum_sum_type,
          Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib,h]
  · fin_cases k <;> fin_cases l <;>
      simp [edgeFlux,edgeSource,edgeTarget,weightedRows,complexes,exponents,
        privateExponents,privateZ,sharedExponents,Fintype.sum_sum_type,
        Fintype.sum_prod_type,Fin.sum_univ_succ,K]
    simp [Finset.sum_add_distrib]
  · fin_cases k <;> fin_cases l <;>
      simp [edgeFlux,edgeSource,edgeTarget,weightedRows,complexes,exponents,
        privateExponents,privateZ,sharedExponents,Fintype.sum_sum_type,
        Fintype.sum_prod_type,Fin.sum_univ_succ]
  · fin_cases k <;> fin_cases l <;>
      simp [edgeFlux,edgeSource,edgeTarget,weightedRows,complexes,exponents,
        privateExponents,privateZ,sharedExponents,Fintype.sum_sum_type,
        Fintype.sum_prod_type,Fin.sum_univ_succ] <;> linarith [hs]

end SharedResourceRealizations
