module
public import proofs.SharedResourceDynamics.CirculationEntropy

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

noncomputable def logDisplacement {S : Type*} (xref x : S → ℝ) (s : S) : ℝ :=
  Real.log (x s)-Real.log (xref s)

noncomputable def naturalMonomial {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (x : S → ℝ) (c : C) : ℝ := ∏ s,x s^y c s

noncomputable def naturalCoefficientField {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (x : S → ℝ) (s : S) : ℝ :=
  ∑ c,b c s*naturalMonomial y x c

theorem natural_monomial_positive {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (x : S → ℝ) (hx : ∀ s,0 < x s) (c : C) :
    0 < naturalMonomial y x c := Finset.prod_pos (fun s _ => pow_pos (hx s) _)

theorem exp_linear_potential_monomial_ratio {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (xref x : S → ℝ)
    (href : ∀ s,0 < xref s) (hx : ∀ s,0 < x s) (c : C) :
    Real.exp (linearPotential (fun c s => (y c s:ℝ)) (logDisplacement xref x) c)=
      naturalMonomial y x c/naturalMonomial y xref c := by
  unfold linearPotential
  rw [Real.exp_sum]
  have he (s : S) : Real.exp (logDisplacement xref x s*(y c s:ℝ))=
      (x s/xref s)^y c s := by
    rw [mul_comm,Real.exp_nat_mul,logDisplacement,Real.exp_sub,
      Real.exp_log (hx s),Real.exp_log (href s)]
  simp_rw [he,div_pow]
  exact Finset.prod_div_distrib (fun s => x s^y c s) (fun s => xref s^y c s)

theorem monomial_reference_factor {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (xref x : S → ℝ)
    (href : ∀ s,0 < xref s) (hx : ∀ s,0 < x s) (c : C) :
    naturalMonomial y x c=
      Real.exp (linearPotential (fun c s => (y c s:ℝ)) (logDisplacement xref x) c)*
        naturalMonomial y xref c := by
  exact ((eq_div_iff (natural_monomial_positive y xref href c).ne').mp
    (exp_linear_potential_monomial_ratio y xref x href hx c)).symm

theorem log_displacement_ne_zero {S : Type*} (xref x : S → ℝ)
    (href : ∀ s,0 < xref s) (hx : ∀ s,0 < x s) (hne : x ≠ xref) :
    logDisplacement xref x ≠ 0 := by
  intro hz
  apply hne
  funext s
  have hs : Real.log (x s)=Real.log (xref s) :=
    sub_eq_zero.mp (congrFun hz s)
  have he := congrArg Real.exp hs
  simpa only [Real.exp_log (hx s),Real.exp_log (href s)] using he

/-- The ordinary entropy gradient, evaluated on the literal polynomial
field, equals the circulation expression. No ODE or graph hypothesis is
hidden in either side of the identity. -/
theorem coefficient_entropy_identity {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref x : S → ℝ)
    (href : ∀ s,0 < xref s) (hx : ∀ s,0 < x s) (q : C → C → ℝ)
    (hrow : ∀ c s,∑ t,q c t*((y t s:ℝ)-y c s)=naturalMonomial y xref c*b c s) :
    (∑ s,logDisplacement xref x s*naturalCoefficientField y b x s)=
      circulationEntropyDerivative q
        (linearPotential (fun c s => (y c s:ℝ)) (logDisplacement xref x)) := by
  let ell := logDisplacement xref x
  let L := linearPotential (fun c s => (y c s:ℝ)) ell
  calc
    _ = ∑ c,naturalMonomial y x c*(∑ s,ell s*b c s) := by
      unfold naturalCoefficientField
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ c,Real.exp (L c)*
        (naturalMonomial y xref c*(∑ s,ell s*b c s)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [monomial_reference_factor y xref x href hx c]
      ring
    _ = ∑ c,Real.exp (L c)*(∑ t,q c t*(L t-L c)) := by
      exact Finset.sum_congr rfl (fun c _ => congrArg (fun r => Real.exp (L c)*r)
        (potential_row_identity (fun c s => (y c s:ℝ)) b
          (naturalMonomial y xref) q hrow ell c))
    _ = _ := by
      unfold circulationEntropyDerivative
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem strict_coefficient_entropy {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref x : S → ℝ)
    (href : ∀ s,0 < xref s) (hx : ∀ s,0 < x s) (q : C → C → ℝ)
    (hq : BalancedRows (fun c s => (y c s:ℝ))
      (fun c s => naturalMonomial y xref c*b c s) q)
    (hrank : ∀ ell : S → ℝ,(∀ c,∑ s,ell s*b c s=0) → ell=0)
    (hne : x ≠ xref) :
    (∑ s,logDisplacement xref x s*naturalCoefficientField y b x s) < 0 := by
  rw [coefficient_entropy_identity y b xref x href hx q hq.2.2]
  exact strict_circulation_entropy (fun c s => (y c s:ℝ)) b
    (naturalMonomial y xref) (natural_monomial_positive y xref href) q hq hrank
    (logDisplacement xref x) (log_displacement_ne_zero xref x href hx hne)

end SharedResourceDynamics
