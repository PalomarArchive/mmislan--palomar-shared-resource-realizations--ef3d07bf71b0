module
public import proofs.SharedResourceRealizations.Source
public import proofs.SharedResourceRealizations.Circulation
public import proofs.DisguisedToricAssemblies.CACSufficient

@[expose] public section

namespace SharedResourceRealizations

abbrev FluxEdge (I : Type*) := (I × Fin 12) ⊕ Fin 7

structure FluxData (I : Type*) where
  a : I → ℝ
  b : I → ℝ
  e : I → ℝ
  A : I → ℝ
  B : I → ℝ
  T : I → ℝ
  w : I → ℝ
  U : ℝ
  V : ℝ
  H : ℝ
  d : ℝ
noncomputable def K {I : Type*} (r : FluxData I) (i : I) : ℝ := r.A i-r.w i
noncomputable def J {I : Type*} (r : FluxData I) (i : I) : ℝ := r.e i*(r.B i-r.T i)
noncomputable def jp {I : Type*} (r : FluxData I) (i : I) : ℝ := max (J r i) 0
noncomputable def jm {I : Type*} (r : FluxData I) (i : I) : ℝ := max (-J r i) 0
noncomputable def tau {I : Type*} (r : FluxData I) : ℝ := max 0 (r.V-3/2*r.H)
def edgeSource {I : Type*} : FluxEdge I → Complex I := Sum.elim
  (fun ik => (![.inr 0,.inr 0,.inl (ik.1,0),.inl (ik.1,2),
    .inl (ik.1,0),.inl (ik.1,0),.inl (ik.1,0),.inl (ik.1,0),
    .inl (ik.1,1),.inl (ik.1,1),.inl (ik.1,1),.inl (ik.1,3)] : Fin 12 → Complex I) ik.2)
  (fun k => .inr ((![1,1,1,3,2,2,2] : Fin 7 → Fin 4) k))
def edgeTarget {I : Type*} : FluxEdge I → Complex I := Sum.elim
  (fun ik => (![.inl (ik.1,0),.inl (ik.1,1),.inl (ik.1,2),.inl (ik.1,0),
    .inl (ik.1,1),.inr 1,.inr 0,.inl (ik.1,3),
    .inl (ik.1,3),.inl (ik.1,0),.inr 0,.inl (ik.1,1)] : Fin 12 → Complex I) ik.2)
  (fun k => .inr ((![2,3,0,2,1,3,0] : Fin 7 → Fin 4) k))
noncomputable def edgeFlux {I : Type*} [Fintype I] (r : FluxData I) : FluxEdge I → ℝ := Sum.elim
  (fun ik => (![r.a ik.1,r.b ik.1,r.w ik.1,r.w ik.1,K r ik.1,K r ik.1,
    r.w ik.1+jm r ik.1,jm r ik.1,r.e ik.1*r.B ik.1-jp r ik.1,
    2*jp r ik.1,r.B ik.1-jp r ik.1,r.e ik.1*r.T ik.1] : Fin 12 → ℝ) ik.2)
  (![r.U,tau r,tau r,r.V,3*r.H-2*r.V+2*tau r,r.V-tau r,(∑ i, K r i)-tau r])

noncomputable def flux {I : Type*} [Fintype I] [DecidableEq I] (r : FluxData I) :
    Complex I → Complex I → ℝ := edgeMatrix edgeSource edgeTarget (edgeFlux r)

def FluxData.Balanced {I : Type*} [Fintype I] (r : FluxData I) : Prop :=
  (∀ i, r.a i=r.w i+2*K r i-2*J r i ∧ r.b i=r.B i-K r i+J r i) ∧
  (∑ i, K r i)=r.U+2*r.V-3*r.H
def FluxData.Admissible {I : Type*} [Fintype I] (r : FluxData I) : Prop :=
  (∀ i, 0 ≤ r.a i ∧ 0 ≤ r.b i ∧ 0 ≤ r.e i ∧ 0 ≤ r.B i ∧ 0 ≤ r.T i ∧
    0 ≤ r.w i ∧ 0 ≤ K r i ∧ J r i ≤ r.B i) ∧
  0 ≤ r.U ∧ 0 ≤ r.V ∧ 0 ≤ r.H ∧ 0 ≤ r.d ∧ r.U+r.V=(2+r.d)*r.H

theorem edgeFlux_nonneg {I : Type*} [Fintype I] (r : FluxData I)
    (hb : r.Balanced) (ha : r.Admissible) : ∀ t, 0 ≤ edgeFlux r t := by
  have htV : tau r ≤ r.V := by
    apply max_le
    · exact ha.2.2.1
    · linarith [ha.2.2.2.1]
  have htK : tau r ≤ ∑ i, K r i := by
    apply max_le
    · exact Finset.sum_nonneg (fun i _ => (ha.1 i).2.2.2.2.2.2.1)
    · rw [hb.2]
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

theorem flux_balanced {I : Type*} [Fintype I] [DecidableEq I] (r : FluxData I)
    (hb : r.Balanced) : ∀ c, ∑ j, flux r c j = ∑ j, flux r j c := by
  intro c
  unfold flux
  rw [edgeMatrix_out,edgeMatrix_in]
  rcases c with ⟨i,k⟩ | k
  · have hj := DisguisedToricAssemblies.positive_part_difference (J r i)
    have he : r.e i*r.B i-r.e i*r.T i=J r i := by dsimp [J]; ring
    obtain ⟨haa,hbb⟩ := hb.1 i
    fin_cases k <;> simp [edgeFlux,edgeSource,edgeTarget,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib] <;>
      dsimp [jp,jm] at * <;> linarith
  · have hj : (∑ i, (jp r i-jm r i)) = ∑ i, J r i := by
      apply Finset.sum_congr rfl
      intro i _
      exact DisguisedToricAssemblies.positive_part_difference (J r i)
    have hh : (∑ i, (r.a i+r.b i)) = ∑ i, (r.w i+K r i+r.B i-J r i) := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨h1,h2⟩ := hb.1 i
      linarith
    fin_cases k <;> simp [edgeFlux,edgeSource,edgeTarget,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib] <;>
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hj hh <;> linarith [hb.2]

noncomputable def weightedRows {I : Type*} [DecidableEq I] (r : FluxData I) :
    Complex I → Species I → ℝ
  | .inl (i,k), .inl (j,s) => if i=j then
      (![![-2*r.A i,r.A i],![2*r.e i*r.B i,-(1+r.e i)*r.B i],
        ![r.w i,-r.w i],![-2*r.e i*r.T i,r.e i*r.T i]] : Fin 4 → Fin 2 → ℝ) k s else 0
  | .inl (i,k), .inr s => if s=0 then (![r.A i,0,-r.w i,0] : Fin 4 → ℝ) k else 0
  | .inr k, .inl (i,s) => if k=0 then (![r.a i,r.b i] : Fin 2 → ℝ) s else 0
  | .inr k, .inr s => (![![0,0],![-r.U,r.U],![3*r.H,-(2+r.d)*r.H],![-2*r.V,r.V]] : Fin 4 → Fin 2 → ℝ) k s

set_option maxHeartbeats 800000 in
theorem flux_drift {I : Type*} [Fintype I] [DecidableEq I] (r : FluxData I)
    (hb : r.Balanced) (hh : r.U+r.V=(2+r.d)*r.H) :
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
        Fintype.sum_prod_type,Fin.sum_univ_succ] <;> linarith [hb.2]

end SharedResourceRealizations
