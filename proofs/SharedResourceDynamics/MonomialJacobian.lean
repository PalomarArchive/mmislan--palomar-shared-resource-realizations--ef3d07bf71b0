module
public import proofs.SharedResourceDynamics.EntropyCoordinates

@[expose] public section

namespace SharedResourceDynamics
open Filter
open scoped Topology

noncomputable def monomialLogSum {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (x : S → ℝ) (c : C) : ℝ := ∑ s,(y c s:ℝ)*Real.log (x s)

noncomputable def monomialLogDerivativeCLM {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (xref : S → ℝ) (c : C) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ s,((y c s:ℝ)*(xref s)⁻¹) • ContinuousLinearMap.proj s

noncomputable def monomialDerivativeCLM {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (xref : S → ℝ) (c : C) : (S → ℝ) →L[ℝ] ℝ :=
  naturalMonomial y xref c • monomialLogDerivativeCLM y xref c

noncomputable def naturalCoefficientJacobian {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref : S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi (fun s => ∑ c,b c s • monomialDerivativeCLM y xref c)

theorem exp_monomial_log {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (x : S → ℝ) (hx : ∀ s,0 < x s) (c : C) :
    Real.exp (monomialLogSum y x c)=naturalMonomial y x c := by
  unfold monomialLogSum naturalMonomial
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro s _
  rw [Real.exp_nat_mul,Real.exp_log (hx s)]

theorem hasFDerivAt_monomial_log {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (xref : S → ℝ) (href : ∀ s,0 < xref s) (c : C) :
    HasFDerivAt (fun x => monomialLogSum y x c) (monomialLogDerivativeCLM y xref c) xref := by
  have hs (s : S) : HasFDerivAt (fun x : S → ℝ => (y c s:ℝ)*Real.log (x s))
      (((y c s:ℝ)*(xref s)⁻¹) •
        (ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ)) xref := by
    have hlog := (Real.hasDerivAt_log (href s).ne').comp_hasFDerivAt xref
      (ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ).hasFDerivAt
    simpa only [smul_smul,Function.comp_def,ContinuousLinearMap.proj_apply] using
      hlog.const_mul (y c s:ℝ)
  simpa only [monomialLogSum,monomialLogDerivativeCLM] using
    HasFDerivAt.fun_sum (u:=Finset.univ) (fun s _ => hs s)

/-- Natural monomials are differentiated at the actual positive state.
The exp/log computation is used only on its positive neighborhood. -/
theorem hasFDerivAt_natural_monomial {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (xref : S → ℝ) (href : ∀ s,0 < xref s) (c : C) :
    HasFDerivAt (fun x => naturalMonomial y x c) (monomialDerivativeCLM y xref c) xref := by
  have hcalc := (hasFDerivAt_monomial_log y xref href c).exp
  rw [exp_monomial_log y xref href c] at hcalc
  have hnear : ∀ᶠ x : S → ℝ in 𝓝 xref,∀ s,0 < x s :=
    eventually_all.mpr (fun s => (isOpen_lt continuous_const (continuous_apply s)).mem_nhds (href s))
  apply hcalc.congr_of_eventuallyEq
  filter_upwards [hnear] with x hx
  exact (exp_monomial_log y x hx c).symm

theorem hasFDerivAt_natural_coefficient_field {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref : S → ℝ) (href : ∀ s,0 < xref s) :
    HasFDerivAt (naturalCoefficientField y b) (naturalCoefficientJacobian y b xref) xref := by
  apply hasFDerivAt_pi.mpr
  intro s
  exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun c _ =>
    (hasFDerivAt_natural_monomial y xref href c).const_mul (b c s))

theorem monomial_derivative_apply {C S : Type*} [Fintype S]
    (y : C → S → ℕ) (xref h : S → ℝ) (c : C) :
    monomialDerivativeCLM y xref c h=naturalMonomial y xref c*
      linearPotential (fun c s => (y c s:ℝ)) (fun s => h s/xref s) c := by
  simp only [monomialDerivativeCLM,monomialLogDerivativeCLM,
    smul_apply,sum_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  unfold linearPotential
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [div_eq_mul_inv]
  ring

theorem natural_coefficient_jacobian_apply {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (xref h : S → ℝ) (s : S) :
    naturalCoefficientJacobian y b xref h s=
      ∑ c,b c s*naturalMonomial y xref c*
        linearPotential (fun c s => (y c s:ℝ)) (fun k => h k/xref k) c := by
  simp only [naturalCoefficientJacobian,ContinuousLinearMap.pi_apply,
    sum_apply,smul_apply,smul_eq_mul]
  simp_rw [monomial_derivative_apply]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end SharedResourceDynamics
