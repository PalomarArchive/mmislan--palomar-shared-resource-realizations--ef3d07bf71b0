module
public import proofs.SharedResourceDynamics.TaylorAlgebra

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

noncomputable def remainderConstant {I : Type*} [Fintype I] (p : Rates I) : ℝ :=
  1+(Fintype.card I:ℝ)+2*(∑ i,|p.e i|)+2*|p.v|

theorem remainderConstant_positive {I : Type*} [Fintype I] (p : Rates I) :
    0 < remainderConstant p := by
  dsimp [remainderConstant]
  have hs : 0 ≤ ∑ i,|p.e i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  positivity

private theorem abs_product_bound (x y r : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |x*y| ≤ r^2 := by
  rw [abs_mul,pow_two]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private theorem abs_square_bound (x r : ℝ) (hx : |x| ≤ r) : |x^2| ≤ r^2 := by
  simpa only [pow_two] using abs_product_bound x x r hx hx

/-- A quantitative bound for every actual field remainder component, before
choosing a norm on the coordinate vector. -/
theorem remainder_component_bounds {I : Type*} [Fintype I] (p : Rates I)
    (h : State I) (r : ℝ) (_hr : 0 ≤ r)
    (hA : ∀ i,|h.A i| ≤ r) (hB : ∀ i,|h.B i| ≤ r) (hz : |h.z| ≤ r) :
    (∀ i,|(quadraticRemainder p h).A i| ≤ remainderConstant p*r^2) ∧
    (∀ i,|(quadraticRemainder p h).B i| ≤ remainderConstant p*r^2) ∧
    |(quadraticRemainder p h).z| ≤ remainderConstant p*r^2 ∧
    |(quadraticRemainder p h).H| ≤ remainderConstant p*r^2 := by
  have hs : 0 ≤ ∑ i,|p.e i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hn : 0 ≤ (Fintype.card I:ℝ) := Nat.cast_nonneg _
  have he (i : I) : |p.e i| ≤ ∑ j,|p.e j| :=
    Finset.single_le_sum (f := fun j => |p.e j|)
      (fun j _ => abs_nonneg (p.e j)) (Finset.mem_univ i)
  have hcA (i : I) : 1+2*|p.e i| ≤ remainderConstant p := by
    dsimp [remainderConstant]
    linarith [he i,abs_nonneg p.v]
  have hcB (i : I) : 1+|p.e i| ≤ remainderConstant p := by
    dsimp [remainderConstant]
    linarith [he i,abs_nonneg (p.e i),abs_nonneg p.v]
  have hcZ : (Fintype.card I:ℝ)+2*|p.v| ≤ remainderConstant p := by
    dsimp [remainderConstant]
    linarith
  have hcH : |p.v| ≤ remainderConstant p := by
    dsimp [remainderConstant]
    linarith [abs_nonneg p.v]
  have hprod (i : I) := abs_product_bound (h.B i) h.z r (hB i) hz
  have hsquare (i : I) := abs_square_bound (h.A i) r (hA i)
  have hzsq := abs_square_bound h.z r hz
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    change |h.B i*h.z-2*p.e i*h.A i^2| ≤ _
    calc
      _ ≤ |h.B i*h.z|+|2*p.e i*h.A i^2| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le (h.B i*h.z) 0 (2*p.e i*h.A i^2)
      _ ≤ r^2+2*|p.e i| *r^2 := by
        apply add_le_add (hprod i)
        simpa only [abs_mul,abs_two,mul_assoc] using
          mul_le_mul_of_nonneg_left (hsquare i) (by positivity : 0 ≤ 2*|p.e i|)
      _ = (1+2*|p.e i|)*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcA i) (sq_nonneg r)
  · intro i
    change |-h.B i*h.z+p.e i*h.A i^2| ≤ _
    calc
      _ ≤ |-h.B i*h.z|+|p.e i*h.A i^2| := abs_add_le _ _
      _ ≤ r^2+|p.e i| *r^2 := by
        apply add_le_add
        · simpa only [neg_mul,abs_neg] using hprod i
        · simpa only [abs_mul] using
            mul_le_mul_of_nonneg_left (hsquare i) (abs_nonneg _)
      _ = (1+|p.e i|)*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcB i) (sq_nonneg r)
  · change |-(∑ i,h.B i*h.z)-2*p.v*h.z^2| ≤ _
    have hsum : |∑ i,h.B i*h.z| ≤ (Fintype.card I:ℝ)*r^2 := by
      calc
        _ ≤ ∑ i,|h.B i*h.z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I,r^2 := Finset.sum_le_sum (fun i _ => hprod i)
        _ = _ := by simp
    calc
      _ ≤ |-(∑ i,h.B i*h.z)|+|2*p.v*h.z^2| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le (-(∑ i,h.B i*h.z)) 0 (2*p.v*h.z^2)
      _ ≤ (Fintype.card I:ℝ)*r^2+2*|p.v| *r^2 := by
        apply add_le_add (by simpa only [abs_neg] using hsum)
        simpa only [abs_mul,abs_two,mul_assoc] using
          mul_le_mul_of_nonneg_left hzsq (by positivity : 0 ≤ 2*|p.v|)
      _ = ((Fintype.card I:ℝ)+2*|p.v|)*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcZ (sq_nonneg r)
  · change |p.v*h.z^2| ≤ _
    calc
      _ ≤ |p.v| *r^2 := by
        simpa only [abs_mul] using mul_le_mul_of_nonneg_left hzsq (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcH (sq_nonneg r)

end SharedResourceDynamics
