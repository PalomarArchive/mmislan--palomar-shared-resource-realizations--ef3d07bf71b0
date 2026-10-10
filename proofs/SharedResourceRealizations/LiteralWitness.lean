module
public import proofs.SharedResourceRealizations.StateCriterion

@[expose] public section

namespace SharedResourceRealizations

theorem activity_positive {I : Type*} (x : State I) (hx : x.Positive) :
    ∀ c, 0 < activity x c := by
  intro c
  rcases c with ⟨i,k⟩ | k
  · fin_cases k <;> simp [activity]
    · exact (hx.1 i).1
    · exact (hx.1 i).2
    · exact mul_pos (hx.1 i).2 hx.2.1
    · exact sq_pos_of_pos (hx.1 i).1
  · fin_cases k <;> simp [activity]
    · exact hx.2.1
    · exact hx.2.2
    · exact sq_pos_of_pos hx.2.1

theorem finite_certificate_realizable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (q : Complex I → Complex I → ℝ)
    (hc : WeightedCertificate p (activity x) q) : RealizableAt p x := by
  let c : Complex I ⊕ Fin 0 → Complex I := Sum.elim id Fin.elim0
  refine ⟨0,Fin.elim0,(fun u v => q (c u) (c v)),?_⟩
  refine ⟨fun u v => hc.1 _ _,fun u => hc.2.1 _,?_,?_⟩
  · intro u
    cases u with
    | inl i => simpa [c,Fintype.sum_sum_type] using hc.2.2.1 i
    | inr i => exact Fin.elim0 i
  · intro u k
    cases u with
    | inl i =>
      simpa [c,Fintype.sum_sum_type,extendedComplexes,extendedRows] using hc.2.2.2 i k
    | inr i => exact Fin.elim0 i

theorem shared_state_characterization {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (hp : p.Positive) (hx : x.Positive) :
    RealizableAt p x ↔ Stationary p x ∧
      ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  constructor
  · rintro ⟨n,z,q,hc⟩
    exact extended_necessary p x z q hc
  · rintro ⟨hs,hbudget⟩
    exact finite_certificate_realizable p x _
      (state_flux_certificate p x hp hx hs (fun i => (hbudget i).1) (fun i => (hbudget i).2))

noncomputable def auxiliaryDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (l : Complex I → Complex I → ℝ) (x : State I) (s : Species I) : ℝ :=
  ∑ c, ∑ t, l c t*(∏ k, coordinates x k^exponents c k)*
    ((exponents t s : ℝ)-exponents c s)

theorem weighted_literal_witness {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (m : Complex I → ℝ) (q : Complex I → Complex I → ℝ)
    (hm : ∀ c, 0 < m c) (hc : WeightedCertificate p m q) :
    (∀ c t, 0 ≤ q c t/m c) ∧
    (∀ c, q c c/m c=0) ∧
    (∀ c, ∑ t, (q c t/m c)*m c = ∑ t, (q t c/m t)*m t) ∧
    (∀ x, auxiliaryDerivative (fun c t => q c t/m c) x=sourceDerivative p x) := by
  have hr := DisguisedToricAssemblies.reconstruct_rates complexes (coefficient p) m q
    hm hc.1 hc.2.2.1 hc.2.2.2
  refine ⟨hr.1,fun c => by rw [hc.2.1,zero_div],hr.2.2.1,?_⟩
  intro x
  funext s
  unfold auxiliaryDerivative
  simp_rw [← activity_monomial]
  change (∑ c, ∑ t, (q c t/m c)*activity x c*(complexes t s-complexes c s))=sourceDerivative p x s
  rw [rates_field_eq complexes (coefficient p) m q hm hc.2.2.2,coefficient_source]

end SharedResourceRealizations
