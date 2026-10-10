module
public import proofs.SharedResourceDynamics.EntropyFunctional
public import proofs.SharedResourceDynamics.TransportedClassicalPermanence

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission

theorem complexes_eq_exponents {I : Type*} [DecidableEq I] :
    (complexes : Complex I → Species I → ℝ)=(fun c s => (exponents c s:ℝ)) := by
  funext c s
  rfl

theorem original_complex_balanced_field_zero {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (xstar : State I) (hxstar : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (coefficient p)) : sourceDerivative p xstar=0 := by
  obtain ⟨q,hq⟩ := natural_realizable_balanced_rows xstar hxstar (coefficient p) hcb
  funext s
  rw [← coefficient_source]
  exact balanced_rows_total_zero complexes (coefficient p) (activity xstar) q hq s

theorem transported_complex_balanced_field_zero {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (xstar : State I) (hxstar : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb)) :
    abSourceDerivative p sa sb xstar=0 := by
  obtain ⟨q,hq⟩ := natural_realizable_balanced_rows xstar hxstar (abCoefficient p sa sb) hcb
  funext s
  rw [← ab_coefficient_source]
  exact balanced_rows_total_zero complexes (abCoefficient p sa sb) (activity xstar) q hq s

theorem original_as_coefficient_field {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) :
    naturalCoefficientField exponents (coefficient p) (coordinates x)=sourceDerivative p x := by
  funext s
  rw [← coefficient_source]
  unfold naturalCoefficientField naturalMonomial
  simp_rw [← activity_monomial]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem transported_as_coefficient_field {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) :
    naturalCoefficientField exponents (abCoefficient p sa sb) (coordinates x)=
      abSourceDerivative p sa sb x := by
  funext s
  rw [← ab_coefficient_source]
  unfold naturalCoefficientField naturalMonomial
  simp_rw [← activity_monomial]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem shared_monomial_activity {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) : naturalMonomial exponents (coordinates x)=activity x := by
  funext c
  exact (activity_monomial x c).symm

/-- Strict entropy dissipation for the original ODE at every other positive
state. The ordinary realization may initially use any finite auxiliaries. -/
theorem original_entropy_strict {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (xstar : State I) (hxstar : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (coefficient p))
    (x : State I) (hx : x.Positive) (hne : coordinates x ≠ coordinates xstar) :
    (∑ s,logDisplacement (coordinates xstar) (coordinates x) s*sourceDerivative p x s) < 0 := by
  obtain ⟨q,hq⟩ := natural_realizable_balanced_rows xstar hxstar (coefficient p) hcb
  have hq' : BalancedRows (fun c s => (exponents c s:ℝ))
      (fun c s => naturalMonomial exponents (coordinates xstar) c*coefficient p c s) q := by
    rw [← complexes_eq_exponents]
    simpa only [shared_monomial_activity] using hq
  have h := strict_coefficient_entropy exponents (coefficient p) (coordinates xstar) (coordinates x)
    (coordinates_positive xstar hxstar) (coordinates_positive x hx) q hq'
    (coefficient_annihilator_eq_zero p hp) hne
  simpa only [original_as_coefficient_field] using h

theorem transported_entropy_strict {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ)
    (xstar : State I) (hxstar : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb))
    (x : State I) (hx : x.Positive) (hne : coordinates x ≠ coordinates xstar) :
    (∑ s,logDisplacement (coordinates xstar) (coordinates x) s*abSourceDerivative p sa sb x s) < 0 := by
  obtain ⟨q,hq⟩ := natural_realizable_balanced_rows xstar hxstar (abCoefficient p sa sb) hcb
  have hq' : BalancedRows (fun c s => (exponents c s:ℝ))
      (fun c s => naturalMonomial exponents (coordinates xstar) c*abCoefficient p sa sb c s) q := by
    rw [← complexes_eq_exponents]
    simpa only [shared_monomial_activity] using hq
  have h := strict_coefficient_entropy exponents (abCoefficient p sa sb)
    (coordinates xstar) (coordinates x) (coordinates_positive xstar hxstar) (coordinates_positive x hx)
    q hq' (ab_coefficient_annihilator_eq_zero p hp sa sb) hne
  simpa only [transported_as_coefficient_field] using h

noncomputable def entropyFieldDerivative {S : Type*} [Fintype S]
    (xref : S → ℝ) (F : (S → ℝ) → (S → ℝ)) (x : S → ℝ) : ℝ :=
  ∑ s,logDisplacement xref x s*F x s

@[simp] theorem entropy_field_derivative_self {S : Type*} [Fintype S]
    (xref : S → ℝ) (F : (S → ℝ) → (S → ℝ)) : entropyFieldDerivative xref F xref=0 := by
  simp [entropyFieldDerivative,logDisplacement]

theorem continuousAt_entropy_field_derivative {S : Type*} [Fintype S]
    (xref x : S → ℝ) (F : (S → ℝ) → (S → ℝ))
    (hF : ContinuousAt F x) (hx : ∀ s,0 < x s) :
    ContinuousAt (entropyFieldDerivative xref F) x := by
  unfold entropyFieldDerivative logDisplacement
  apply tendsto_finsetSum (Finset.univ : Finset S)
  intro s _
  have heval : ContinuousAt (fun y : S → ℝ => y s) x :=
    (continuous_apply s).continuousAt
  have hlog : ContinuousAt (fun y : S → ℝ => Real.log (y s)) x :=
    heval.log (hx s).ne'
  have hcomponent : ContinuousAt (fun y : S → ℝ => F y s) x := by
    simpa only [Function.comp_def] using (continuous_apply s).continuousAt.comp hF
  exact (hlog.sub continuousAt_const).mul hcomponent

end SharedResourceDynamics
