module
public import proofs.SharedResourceRealizations.ParameterLiteral

@[expose] public section

namespace SharedResourceRealizations

noncomputable def sharingRates (I : Type*) (u v : ℝ) : Rates I :=
  ⟨fun _ => 1/8,fun _ => 1/8,fun _ => 2,u,v,1⟩

theorem sharingRates_positive (I : Type*) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (sharingRates I u v).Positive := by
  refine ⟨fun _ => by norm_num [sharingRates],hu,hv,by norm_num [sharingRates]⟩

theorem current_at_cut_zero {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) :
    reducedK p i (upperCut p i)=0 := by
  let r := upperCut p i
  have hr : 0 < r := upperCut_pos p hp i
  have heq := (quadraticCut_spec (cutP p i) (cutQ p i) (cutT p i)
    (cut_coefficients p hp i).1 (cut_coefficients p hp i).2).2
  have hid := cut_polynomial_identity p i r hr.le
  have hpoly : cutP p i*r^2+cutQ p i*r+cutT p i=0 := heq
  rw [hpoly] at hid
  have hden : (r+2)^2 ≠ 0 := ne_of_gt (sq_pos_of_pos (by linarith : 0 < r+2))
  have hroot : p.e i*(r*reducedB p i r)^2+r*reducedB p i r=privateT p i r := by
    have h := (mul_eq_zero.mp hid).resolve_right hden
    linarith
  have ha := positiveRoot_unique (p.e i) (privateT p i r) (r*reducedB p i r)
    (hp.1 i).2.2.le (privateT_pos p hp i r hr.le)
    (mul_nonneg hr.le (reducedB_pos p hp i r hr.le).le) hroot
  change reducedA p i r-r*reducedB p i r=0
  exact sub_eq_zero.mpr ha.symm

theorem sharing_at_one {I : Type*} (u v : ℝ) (i : I) :
    reducedB (sharingRates I u v) i 1=1/8 ∧
    reducedA (sharingRates I u v) i 1=1/4 ∧
    reducedK (sharingRates I u v) i 1=1/8 := by
  have hB : reducedB (sharingRates I u v) i 1=1/8 := by norm_num [reducedB,sharingRates]
  have hT : privateT (sharingRates I u v) i 1=3/8 := by
    unfold privateT
    rw [hB]
    norm_num [sharingRates]
  have hA : reducedA (sharingRates I u v) i 1=1/4 := by
    unfold reducedA
    rw [hT]
    exact (positiveRoot_unique 2 (3/8) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  exact ⟨hB,hA,by norm_num [reducedK,hA,hB]⟩

theorem sharing_lowerEndpoint {I : Type*} [Fintype I] [Nonempty I] (u v : ℝ) :
    lowerEndpoint (sharingRates I u v)=1 := by
  have hcut : lowerCut (sharingRates I u v)=(fun _ : I => (1:ℝ)) := by
    funext i
    norm_num [lowerCut,sharingRates]
  unfold lowerEndpoint
  rw [hcut,Finset.sup'_const]
  norm_num [resourceCut,sharingRates]

/-- The number of identical modules sharing one resource has the exact boundary
v <= card(I)/8, for every positive u,v and every nonempty finite I. -/
theorem sharing_threshold {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    DisguisedToric (sharingRates I u v) ↔ v ≤ (Fintype.card I : ℝ)/8 := by
  let p := sharingRates I u v
  have hp : p.Positive := sharingRates_positive I u v hu hv
  rw [shared_parameter_characterization p hp]
  have hL : lowerEndpoint p=1 := sharing_lowerEndpoint u v
  have hLU : 1 ≤ upperEndpoint p := by
    apply (le_upperEndpoint_iff p 1).mpr
    intro i
    apply (current_cut_iff p hp i 1 (by norm_num)).mp
    rw [(sharing_at_one u v i).2.2]
    norm_num
  have hU : ∀ i, upperEndpoint p=upperCut p i := by
    intro i
    have heq : ∀ j, upperCut p j=upperCut p i := by
      intro j
      rfl
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ i)
    · apply (le_upperEndpoint_iff p _).mpr
      intro j
      exact le_of_eq (heq j).symm
  have hKU : ∀ i, reducedK p i (upperEndpoint p)=0 := by
    intro i
    rw [hU i]
    exact current_at_cut_zero p hp i
  have hR1 : residual p 1=v-(Fintype.card I : ℝ)/8 := by
    unfold residual
    dsimp only [p]
    simp only [sharing_at_one u v,Finset.sum_const,Finset.card_univ]
    dsimp [sharedG,p,sharingRates]
    ring
  have hRU : 0 ≤ residual p (upperEndpoint p) := by
    unfold residual
    simp only [hKU,Finset.sum_const_zero,sub_zero]
    change 0 ≤ (v*(1+2*1)*(upperEndpoint p)^2-u*(1-1)*upperEndpoint p)/(2+1)
    nlinarith [mul_nonneg hv.le (sq_nonneg (upperEndpoint p))]
  unfold EndpointTest
  rw [hL,hR1]
  constructor
  · rintro ⟨_,h,_⟩; linarith
  · intro h
    exact ⟨hLU,by linarith,hRU⟩

noncomputable def sharingBoundary : State (Fin 2) :=
  ⟨fun _ => 1/4,fun _ => 1/8,1,5/12⟩

theorem sharing_boundary_certificate :
    sharingBoundary.Positive ∧ Stationary (sharingRates (Fin 2) 1 (1/4)) sharingBoundary ∧
    (∀ i, 0 ≤ sharingBoundary.A i-sharingBoundary.B i*sharingBoundary.z ∧
      (sharingRates (Fin 2) 1 (1/4)).e i*(sharingBoundary.B i-sharingBoundary.A i^2) ≤ sharingBoundary.B i) := by
  refine ⟨⟨fun _ => by norm_num [sharingBoundary],by norm_num [sharingBoundary],by norm_num [sharingBoundary]⟩,?_,?_⟩
  · refine ⟨fun _ => ⟨?_,?_⟩,?_,?_⟩ <;>
      norm_num [fA,fB,fZ,fH,sharingBoundary,sharingRates,Fin.sum_univ_succ]
  · intro i
    norm_num [sharingBoundary,sharingRates]

theorem sharing_boundary_literal :
    ∃ l : Complex (Fin 2) → Complex (Fin 2) → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ t, l c t*activity sharingBoundary c=∑ t, l t c*activity sharingBoundary t) ∧
      (∀ y, auxiliaryDerivative l y=sourceDerivative (sharingRates (Fin 2) 1 (1/4)) y) := by
  have h := sharing_boundary_certificate
  let p := sharingRates (Fin 2) 1 (1/4)
  let q := flux (stateData p sharingBoundary)
  have hc := state_flux_certificate p sharingBoundary
    (sharingRates_positive _ _ _ (by norm_num) (by norm_num))
    h.1 h.2.1 (fun i => (h.2.2 i).1) (fun i => (h.2.2 i).2)
  exact ⟨(fun c t => q c t/activity sharingBoundary c),
    weighted_literal_witness p (activity sharingBoundary) q
      (activity_positive sharingBoundary h.1) hc⟩

end SharedResourceRealizations
