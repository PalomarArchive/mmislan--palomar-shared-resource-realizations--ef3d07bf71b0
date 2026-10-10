module
public import proofs.SharedResourceDynamics.CirculationCoercivity

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

noncomputable def expDefect (A B : ℝ) : ℝ :=
  Real.exp B-Real.exp A-Real.exp A*(B-A)

theorem exp_defect_factor (A B : ℝ) :
    expDefect A B=Real.exp A*(Real.exp (B-A)-(B-A)-1) := by
  have he : Real.exp B=Real.exp A*Real.exp (B-A) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold expDefect
  rw [he]
  ring

theorem exp_defect_nonneg (A B : ℝ) : 0 ≤ expDefect A B := by
  rw [exp_defect_factor]
  exact mul_nonneg (Real.exp_pos A).le (by linarith [Real.add_one_le_exp (B-A)])

theorem exp_defect_positive (A B : ℝ) (h : B ≠ A) : 0 < expDefect A B := by
  rw [exp_defect_factor]
  have hd : B-A ≠ 0 := sub_ne_zero.mpr h
  exact mul_pos (Real.exp_pos A) (by linarith [Real.add_one_lt_exp hd])

noncomputable def circulationEntropyDerivative {C : Type*} [Fintype C]
    (q : C → C → ℝ) (L : C → ℝ) : ℝ :=
  ∑ c,∑ t,q c t*Real.exp (L c)*(L t-L c)

theorem circulation_entropy_identity {C : Type*} [Fintype C]
    (q : C → C → ℝ) (hb : ∀ c,∑ t,q c t=∑ t,q t c) (L : C → ℝ) :
    circulationEntropyDerivative q L=-(∑ c,∑ t,q c t*expDefect (L c) (L t)) := by
  have hb' := DisguisedToricAssemblies.circulation_potential q (fun c => Real.exp (L c)) hb
  have hid (c t : C) : q c t*Real.exp (L c)*(L t-L c)=
      q c t*(Real.exp (L t)-Real.exp (L c))-q c t*expDefect (L c) (L t) := by
    unfold expDefect
    ring
  unfold circulationEntropyDerivative
  simp_rw [hid,Finset.sum_sub_distrib]
  rw [hb',zero_sub]

theorem circulation_entropy_nonpos {C : Type*} [Fintype C]
    (q : C → C → ℝ) (hq : ∀ c t,0 ≤ q c t)
    (hb : ∀ c,∑ t,q c t=∑ t,q t c) (L : C → ℝ) :
    circulationEntropyDerivative q L ≤ 0 := by
  rw [circulation_entropy_identity q hb L]
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun c _ =>
    Finset.sum_nonneg (fun t _ => mul_nonneg (hq c t) (exp_defect_nonneg _ _))))

theorem circulation_entropy_strict_of_quadratic {C : Type*} [Fintype C]
    (q : C → C → ℝ) (hq : ∀ c t,0 ≤ q c t)
    (hb : ∀ c,∑ t,q c t=∑ t,q t c) (L : C → ℝ)
    (hQ : 0 < fluxQuadratic q L) : circulationEntropyDerivative q L < 0 := by
  classical
  obtain ⟨c,t,hterm⟩ : ∃ c t,q c t*(L t-L c)^2 ≠ 0 := by
    by_contra! hz
    have hid : fluxQuadratic q L=0 := by
      unfold fluxQuadratic
      simp_rw [hz,Finset.sum_const_zero]
    linarith
  have hqne : q c t ≠ 0 := fun h => hterm (by rw [h,zero_mul])
  have hqpos : 0 < q c t := lt_of_le_of_ne (hq c t) hqne.symm
  have hLne : L t ≠ L c := fun h => hterm (by simp [h])
  have hpos : 0 < q c t*expDefect (L c) (L t) :=
    mul_pos hqpos (exp_defect_positive _ _ hLne)
  have htermle : q c t*expDefect (L c) (L t) ≤ ∑ j,q c j*expDefect (L c) (L j) :=
    Finset.single_le_sum (f := fun j : C => q c j*expDefect (L c) (L j))
      (fun j (_ : j ∈ (Finset.univ : Finset C)) =>
      mul_nonneg (hq c j) (exp_defect_nonneg _ _)) (Finset.mem_univ t)
  have hrowle : (∑ j,q c j*expDefect (L c) (L j)) ≤
      ∑ i,∑ j,q i j*expDefect (L i) (L j) :=
    Finset.single_le_sum (f := fun i : C => ∑ j,q i j*expDefect (L i) (L j))
      (fun i (_ : i ∈ (Finset.univ : Finset C)) =>
      Finset.sum_nonneg (fun j _ => mul_nonneg (hq i j) (exp_defect_nonneg _ _)))
        (Finset.mem_univ c)
  rw [circulation_entropy_identity q hb L]
  exact neg_neg_of_pos (hpos.trans_le (htermle.trans hrowle))

theorem strict_circulation_entropy {C S : Type*} [Fintype C] [Fintype S]
    (y b : C → S → ℝ) (m : C → ℝ) (hm : ∀ c,0 < m c) (q : C → C → ℝ)
    (hq : BalancedRows y (fun c s => m c*b c s) q)
    (hrank : ∀ ell : S → ℝ,(∀ c,∑ s,ell s*b c s=0) → ell=0)
    (ell : S → ℝ) (hell : ell ≠ 0) :
    circulationEntropyDerivative q (linearPotential y ell) < 0 :=
  circulation_entropy_strict_of_quadratic q hq.1 hq.2.1 _
    (flux_quadratic_positive y b m hm q hq hrank ell hell)

end SharedResourceDynamics
