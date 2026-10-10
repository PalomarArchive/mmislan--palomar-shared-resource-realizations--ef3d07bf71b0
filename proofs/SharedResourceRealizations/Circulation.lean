module
public import proofs.DisguisedToricAssemblies.BalancedFlux
public import proofs.DisguisedToricAssemblies.ConvexDual

@[expose] public section

namespace SharedResourceRealizations

noncomputable def edgeMatrix {C E : Type*} [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (i j : C) : ℝ :=
  ∑ r, if s r=i ∧ t r=j then q r else 0

theorem edgeMatrix_nonneg {C E : Type*} [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (hq : ∀ r, 0 ≤ q r) (i j : C) :
    0 ≤ edgeMatrix s t q i j := by
  apply Finset.sum_nonneg
  intro r _
  split_ifs
  · exact hq r
  · exact le_rfl

theorem edgeMatrix_diag {C E : Type*} [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (hn : ∀ r, s r ≠ t r) (i : C) :
    edgeMatrix s t q i i = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  split_ifs with h
  · exact False.elim (hn r (h.1.trans h.2.symm))
  · rfl

theorem edgeMatrix_out {C E : Type*} [Fintype C] [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (i : C) :
    (∑ j, edgeMatrix s t q i j) = ∑ r, if s r=i then q r else 0 := by
  unfold edgeMatrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : s r=i <;> simp [h]

theorem edgeMatrix_in {C E : Type*} [Fintype C] [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (i : C) :
    (∑ j, edgeMatrix s t q j i) = ∑ r, if t r=i then q r else 0 := by
  unfold edgeMatrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : t r=i <;> simp [h]

theorem edgeMatrix_drift {C E S : Type*} [Fintype C] [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (y : C → S → ℝ) (i : C) (k : S) :
    (∑ j, edgeMatrix s t q i j*(y j k-y i k)) =
      ∑ r, if s r=i then q r*(y (t r) k-y i k) else 0 := by
  unfold edgeMatrix
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : s r=i <;> simp [h, ite_mul]

theorem rates_field_eq {C S : Type*} [Fintype C]
    (y b : C → S → ℝ) (m : C → ℝ) (q : C → C → ℝ)
    (hm : ∀ i, 0 < m i)
    (hd : ∀ i k, ∑ j, q i j*(y j k-y i k)=m i*b i k)
    (w : C → ℝ) (k : S) :
    (∑ i, ∑ j, (q i j/m i)*w i*(y j k-y i k)) = ∑ i, w i*b i k := by
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, (q i j/m i)*w i*(y j k-y i k)) =
        w i/m i*(∑ j, q i j*(y j k-y i k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = w i*b i k := by
      rw [hd]
      field_simp [(hm i).ne']

end SharedResourceRealizations
