module
public import proofs.SharedResourceDynamics.BalancedRowsExtraction

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

noncomputable def linearPotential {C S : Type*} [Fintype S]
    (y : C → S → ℝ) (ell : S → ℝ) (c : C) : ℝ := ∑ s,ell s*y c s

noncomputable def fluxQuadratic {C : Type*} [Fintype C]
    (q : C → C → ℝ) (L : C → ℝ) : ℝ := ∑ c,∑ t,q c t*(L t-L c)^2

theorem potential_row_identity {C S : Type*} [Fintype C] [Fintype S]
    (y b : C → S → ℝ) (m : C → ℝ) (q : C → C → ℝ)
    (hrow : ∀ c s,∑ t,q c t*(y t s-y c s)=m c*b c s)
    (ell : S → ℝ) (c : C) :
    m c*(∑ s,ell s*b c s)=∑ t,q c t*(linearPotential y ell t-linearPotential y ell c) := by
  calc
    _ = ∑ s,ell s*(m c*b c s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ s,∑ t,ell s*(q c t*(y t s-y c s)) := by
      simp_rw [← hrow,Finset.mul_sum]
    _ = ∑ t,∑ s,ell s*(q c t*(y t s-y c s)) := Finset.sum_comm
    _ = _ := by
      unfold linearPotential
      simp_rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem flux_quadratic_nonneg {C : Type*} [Fintype C]
    (q : C → C → ℝ) (hq : ∀ c t,0 ≤ q c t) (L : C → ℝ) : 0 ≤ fluxQuadratic q L :=
  Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun t _ => mul_nonneg (hq c t) (sq_nonneg _)))

theorem flux_quadratic_zero_edges {C : Type*} [Fintype C]
    (q : C → C → ℝ) (hq : ∀ c t,0 ≤ q c t) (L : C → ℝ)
    (hzero : fluxQuadratic q L=0) : ∀ c t,q c t*(L t-L c)=0 := by
  classical
  intro c t
  have hrow : (∑ v,q c v*(L v-L c)^2) ≤ fluxQuadratic q L :=
    Finset.single_le_sum
      (f := fun i : C => ∑ j,q i j*(L j-L i)^2)
      (fun i (_ : i ∈ (Finset.univ : Finset C)) =>
        Finset.sum_nonneg (fun j _ => mul_nonneg (hq i j) (sq_nonneg _))) (Finset.mem_univ c)
  have hterm : q c t*(L t-L c)^2 ≤ ∑ v,q c v*(L v-L c)^2 :=
    Finset.single_le_sum (f := fun j : C => q c j*(L j-L c)^2)
      (fun j (_ : j ∈ (Finset.univ : Finset C)) =>
      mul_nonneg (hq c j) (sq_nonneg _)) (Finset.mem_univ t)
  have hz : q c t*(L t-L c)^2=0 :=
    le_antisymm (by rw [hzero] at hrow; exact hterm.trans hrow)
      (mul_nonneg (hq c t) (sq_nonneg _))
  rcases mul_eq_zero.mp hz with hqz | hL
  · rw [hqz,zero_mul]
  · have hdiff : L t-L c=0 := sq_eq_zero_iff.mp hL
    rw [hdiff,mul_zero]

/-- Strictness follows from coefficient rank, even when the chosen balanced
realization has several linkage classes or omits original vertices. -/
theorem flux_quadratic_positive {C S : Type*} [Fintype C] [Fintype S]
    (y b : C → S → ℝ) (m : C → ℝ) (hm : ∀ c,0 < m c) (q : C → C → ℝ)
    (hq : BalancedRows y (fun c s => m c*b c s) q)
    (hrank : ∀ ell : S → ℝ,(∀ c,∑ s,ell s*b c s=0) → ell=0)
    (ell : S → ℝ) (hell : ell ≠ 0) : 0 < fluxQuadratic q (linearPotential y ell) := by
  have hn := flux_quadratic_nonneg q hq.1 (linearPotential y ell)
  by_contra hp
  have hz : fluxQuadratic q (linearPotential y ell)=0 := by linarith
  have hedge := flux_quadratic_zero_edges q hq.1 (linearPotential y ell) hz
  apply hell
  apply hrank ell
  intro c
  have hid := potential_row_identity y b m q hq.2.2 ell c
  simp_rw [hedge,Finset.sum_const_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_left (hm c).ne'

theorem strict_circulation_quadratic {C S : Type*} [Fintype C] [Fintype S]
    (y b : C → S → ℝ) (m : C → ℝ) (hm : ∀ c,0 < m c) (q : C → C → ℝ)
    (hq : BalancedRows y (fun c s => m c*b c s) q)
    (hrank : ∀ ell : S → ℝ,(∀ c,∑ s,ell s*b c s=0) → ell=0)
    (ell : S → ℝ) (hell : ell ≠ 0) :
    (∑ c,∑ t,q c t*linearPotential y ell c*
      (linearPotential y ell t-linearPotential y ell c)) < 0 := by
  rw [circulation_quadratic_identity q (linearPotential y ell) hq.2.1]
  exact mul_neg_of_neg_of_pos (by norm_num)
    (flux_quadratic_positive y b m hm q hq hrank ell hell)

end SharedResourceDynamics
