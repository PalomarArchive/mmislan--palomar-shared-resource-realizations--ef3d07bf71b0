module
public import proofs.SharedResourceRealizations.ABTransferSource

@[expose] public section

namespace SharedResourceRealizations

def TransportBalanced {I : Type*} [Fintype I]
    (r : FluxData I) (ta tb : I → I → ℝ) : Prop :=
  (∀ i, r.a i+transferNet ta i=r.w i+2*K r i-2*J r i ∧
    r.b i+transferNet tb i=r.B i-K r i+J r i) ∧
      (∑ i, K r i)=r.U+2*r.V-3*r.H

noncomputable def abFlux {I : Type*} [Fintype I] [DecidableEq I]
    (r : FluxData I) (ta tb : I → I → ℝ) (c v : Complex I) : ℝ :=
  flux r c v+aTransport ta c v+bTransport tb c v

theorem ab_flux_balanced {I : Type*} [Fintype I] [DecidableEq I]
    (r : FluxData I) (ta tb : I → I → ℝ) (hb : TransportBalanced r ta tb) :
    ∀ c, ∑ j, abFlux r ta tb c j=∑ j, abFlux r ta tb j c := by
  intro c
  unfold abFlux
  simp only [Finset.sum_add_distrib]
  rw [aTransport_out,aTransport_in,bTransport_out,bTransport_in]
  unfold flux
  rw [edgeMatrix_out,edgeMatrix_in]
  rcases c with ⟨i,k⟩ | k
  · have hj := DisguisedToricAssemblies.positive_part_difference (J r i)
    have he : r.e i*r.B i-r.e i*r.T i=J r i := by dsimp [J]; ring
    obtain ⟨haa,hbb⟩ := hb.1 i
    dsimp [transferNet] at haa hbb
    fin_cases k <;> simp [edgeFlux,edgeSource,edgeTarget,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib] <;>
      dsimp [jp,jm] at * <;> linarith
  · have hj : (∑ i, (jp r i-jm r i))=∑ i, J r i := by
      apply Finset.sum_congr rfl
      intro i _
      exact DisguisedToricAssemblies.positive_part_difference (J r i)
    have hh : (∑ i, (r.a i+r.b i))=∑ i, (r.w i+K r i+r.B i-J r i) := by
      have hh' : (∑ i, (r.a i+r.b i+transferNet ta i+transferNet tb i))=
          ∑ i, (r.w i+K r i+r.B i-J r i) := by
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨h1,h2⟩ := hb.1 i
        linarith
      simpa only [Finset.sum_add_distrib,transferNet_sum,add_zero] using hh'
    fin_cases k <;> simp [edgeFlux,edgeSource,edgeTarget,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib] <;>
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hj hh <;> linarith [hb.2]

theorem bTransport_diag {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (ht : ∀ i, t i i=0) (c : Complex I) : bTransport t c c=0 := by
  rcases c with ⟨i,k⟩ | k
  · by_cases hk : k=1
    · subst k
      simp [bTransport,edgeMatrix,Fintype.sum_prod_type,ite_and,ht]
    · simp [bTransport,edgeMatrix,hk,eq_comm (a:= (1 : Fin 4))]
  · simp [bTransport,edgeMatrix]

theorem ab_stateData_balanced {I : Type*} [Fintype I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (hs : ABStationary p x ta tb) :
    TransportBalanced (stateData p x) ta tb := by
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

theorem ab_stateData_admissible {I : Type*} [Fintype I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (hp : p.Positive) (hx : x.Positive)
    (hs : ABStationary p x ta tb) (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z)
    (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) : (stateData p x).Admissible := by
  refine ⟨fun i => ⟨(hp.1 i).1.le,(hp.1 i).2.1.le,(hp.1 i).2.2.le,
    (hx.1 i).2.le,sq_nonneg _,mul_nonneg (hx.1 i).2.le hx.2.1.le,hK i,hJ i⟩,
    mul_nonneg hp.2.1.le hx.2.1.le,mul_nonneg hp.2.2.1.le (sq_nonneg _),
    hx.2.2.le,hp.2.2.2.le,?_⟩
  have hh := hs.2.2
  dsimp [fH] at hh
  dsimp [stateData]
  linarith

theorem ab_state_flux_certificate {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) (hp : p.Positive) (hx : x.Positive)
    (hta : ∀ i j, 0 ≤ ta i j) (htb : ∀ i j, 0 ≤ tb i j)
    (hda : ∀ i, ta i i=0) (hdb : ∀ i, tb i i=0) (hs : ABStationary p x ta tb)
    (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z) (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) :
    (∀ c v, 0 ≤ abFlux (stateData p x) ta tb c v) ∧
    (∀ c, abFlux (stateData p x) ta tb c c=0) ∧
    (∀ c, ∑ v, abFlux (stateData p x) ta tb c v=∑ v, abFlux (stateData p x) ta tb v c) ∧
    (∀ c s, ∑ v, abFlux (stateData p x) ta tb c v*(complexes v s-complexes c s)=abTransferRows p x ta tb c s) := by
  have hb := ab_stateData_balanced p x ta tb hs
  have ha := ab_stateData_admissible p x ta tb hp hx hs hK hJ
  refine ⟨?_,?_,ab_flux_balanced _ ta tb hb,?_⟩
  · intro c v
    apply add_nonneg
    · apply add_nonneg (edgeMatrix_nonneg _ _ _ (a_edgeFlux_nonneg _ hb.2 ha) c v)
      exact edgeMatrix_nonneg _ _ _ (fun ij : I × I => hta ij.1 ij.2) c v
    · exact edgeMatrix_nonneg _ _ _ (fun ij : I × I => htb ij.1 ij.2) c v
  · intro c
    unfold abFlux flux
    rw [edgeMatrix_diag _ _ _ edgeSource_ne_target,aTransport_diag ta hda,bTransport_diag tb hdb]
    norm_num
  · intro c s
    unfold abFlux
    simp only [add_mul,Finset.sum_add_distrib]
    rw [a_flux_base_drift _ hb.2 ha.2.2.2.2.2,stateData_rows]
    rfl

end SharedResourceRealizations
