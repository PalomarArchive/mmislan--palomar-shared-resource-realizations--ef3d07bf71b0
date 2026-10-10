module
public import proofs.SharedResourceDynamics.MonomialJacobian
public import proofs.SharedResourceDynamics.BilinearEnergy

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

noncomputable def weightedBilinear {S : Type*} [Fintype S]
    (xref h k : S → ℝ) : ℝ := ∑ s,h s*k s/xref s

theorem weighted_bilinear_symm {S : Type*} [Fintype S] (xref h k : S → ℝ) :
    weightedBilinear xref h k=weightedBilinear xref k h :=
  Finset.sum_congr rfl (fun _ _ => by ring)

theorem weighted_bilinear_add {S : Type*} [Fintype S] (xref h k v : S → ℝ) :
    weightedBilinear xref (h+k) v=weightedBilinear xref h v+weightedBilinear xref k v := by
  simp [weightedBilinear,add_mul,add_div,Finset.sum_add_distrib]

theorem weighted_bilinear_smul {S : Type*} [Fintype S]
    (xref : S → ℝ) (r : ℝ) (h v : S → ℝ) :
    weightedBilinear xref (r • h) v=r*weightedBilinear xref h v := by
  unfold weightedBilinear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

noncomputable def weightedEnergyForm {S : Type*} [Fintype S] (xref : S → ℝ) :
    (S → ℝ) →L[ℝ] (S → ℝ) →L[ℝ] ℝ :=
  finiteBilinearCLM (curriedBilinear (weightedBilinear xref)
    (weighted_bilinear_symm xref) (weighted_bilinear_add xref) (weighted_bilinear_smul xref))

@[simp] theorem weighted_energy_form_apply {S : Type*} [Fintype S] (xref h k : S → ℝ) :
    weightedEnergyForm xref h k=weightedBilinear xref h k := rfl

theorem weighted_bilinear_positive {S : Type*} [Fintype S]
    (xref : S → ℝ) (href : ∀ s,0 < xref s) (h : S → ℝ) (hne : h ≠ 0) :
    0 < weightedBilinear xref h h := by
  classical
  obtain ⟨s,hs⟩ : ∃ s,h s ≠ 0 := by
    by_contra! hz
    exact hne (funext hz)
  have hp : 0 < h s*h s/xref s := by
    simpa only [pow_two] using div_pos (sq_pos_of_ne_zero hs) (href s)
  exact hp.trans_le (Finset.single_le_sum
    (f := fun i : S => h i*h i/xref i)
    (fun i (_ : i ∈ (Finset.univ : Finset S)) =>
      div_nonneg (by simpa only [pow_two] using sq_nonneg (h i)) (href i).le)
    (Finset.mem_univ s))

theorem weighted_jacobian_circulation {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref h : S → ℝ) (q : C → C → ℝ)
    (hrow : ∀ c s,∑ t,q c t*((y t s:ℝ)-y c s)=naturalMonomial y xref c*b c s) :
    weightedBilinear xref h (naturalCoefficientJacobian y b xref h)=
      ∑ c,∑ t,q c t*
        linearPotential (fun c s => (y c s:ℝ)) (fun s => h s/xref s) c*
        (linearPotential (fun c s => (y c s:ℝ)) (fun s => h s/xref s) t-
          linearPotential (fun c s => (y c s:ℝ)) (fun s => h s/xref s) c) := by
  let ell := fun s => h s/xref s
  let L := linearPotential (fun c s => (y c s:ℝ)) ell
  calc
    _ = ∑ s,ell s*(∑ c,b c s*naturalMonomial y xref c*L c) := by
      unfold weightedBilinear
      apply Finset.sum_congr rfl
      intro s _
      rw [natural_coefficient_jacobian_apply]
      dsimp [ell,L]
      ring
    _ = ∑ c,L c*(naturalMonomial y xref c*(∑ s,ell s*b c s)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ c,L c*(∑ t,q c t*(L t-L c)) := by
      exact Finset.sum_congr rfl (fun c _ => congrArg (fun r => L c*r)
        (potential_row_identity (fun c s => (y c s:ℝ)) b (naturalMonomial y xref) q hrow ell c))
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem weighted_jacobian_negative {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref : S → ℝ) (href : ∀ s,0 < xref s)
    (q : C → C → ℝ) (hq : BalancedRows (fun c s => (y c s:ℝ))
      (fun c s => naturalMonomial y xref c*b c s) q)
    (hrank : ∀ ell : S → ℝ,(∀ c,∑ s,ell s*b c s=0) → ell=0)
    (h : S → ℝ) (hne : h ≠ 0) :
    weightedBilinear xref h (naturalCoefficientJacobian y b xref h) < 0 := by
  have hell : (fun s => h s/xref s) ≠ 0 := by
    intro hz
    apply hne
    funext s
    have hd : h s/xref s=0 := congrFun hz s
    exact (div_eq_zero_iff.mp hd).resolve_right (href s).ne'
  rw [weighted_jacobian_circulation y b xref h q hq.2.2]
  exact strict_circulation_quadratic (fun c s => (y c s:ℝ)) b
    (naturalMonomial y xref) (natural_monomial_positive y xref href) q hq hrank _ hell

/-- Constructed weighted energy for the true derivative of a balanced
natural-exponent coefficient field of full rank. -/
noncomputable def naturalWeightedEnergy {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref : S → ℝ) (href : ∀ s,0 < xref s)
    (q : C → C → ℝ) (hq : BalancedRows (fun c s => (y c s:ℝ))
      (fun c s => naturalMonomial y xref c*b c s) q)
    (hrank : ∀ ell : S → ℝ,(∀ c,∑ s,ell s*b c s=0) → ell=0) :
    StrictBilinearEnergy (S → ℝ) (naturalCoefficientJacobian y b xref) where
  form := weightedEnergyForm xref
  symmetric := weighted_bilinear_symm xref
  positive := weighted_bilinear_positive xref href
  negative := weighted_jacobian_negative y b xref href q hq hrank

end SharedResourceDynamics
