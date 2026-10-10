module
public import proofs.SharedResourceRealizations.Circulation

@[expose] public section

namespace SharedResourceRealizations

/-- Coefficientwise ordinary mass-action realization at a common activity vector. -/
def OrdinaryCertificate {C S : Type*} [Fintype C]
    (y b : C → S → ℝ) (m : C → ℝ) (l : C → C → ℝ) : Prop :=
  (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
  (∀ c, ∑ t, l c t*m c=∑ t, l t c*m t) ∧
  (∀ c s, ∑ t, l c t*(y t s-y c s)=b c s)

theorem ordinary_flux_equivalence {C S : Type*} [Fintype C]
    (y b : C → S → ℝ) (m : C → ℝ) (hm : ∀ c, 0 < m c) :
    (∃ l, OrdinaryCertificate y b m l) ↔
      ∃ q : C → C → ℝ, (∀ c t, 0 ≤ q c t) ∧ (∀ c, q c c=0) ∧
        (∀ c, ∑ t, q c t=∑ t, q t c) ∧
        (∀ c s, ∑ t, q c t*(y t s-y c s)=m c*b c s) := by
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨fun c t => l c t*m c,fun c t => mul_nonneg (hl.1 c t) (hm c).le,
      fun c => by change l c c*m c=0; rw [hl.2.1 c,zero_mul],hl.2.2.1,?_⟩
    intro c s
    calc
      _ = m c*(∑ t, l c t*(y t s-y c s)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [hl.2.2.2]
  · rintro ⟨q,hn,hd,hb,hr⟩
    have h := DisguisedToricAssemblies.reconstruct_rates y b m q hm hn hb hr
    refine ⟨fun c t => q c t/m c,h.1,fun c => by change q c c/m c=0; rw [hd c,zero_div],h.2.2.1,?_⟩
    intro c s
    calc
      _ = (1/m c)*(∑ t, q c t*(y t s-y c s)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [hr]; field_simp [(hm c).ne']

noncomputable def coefficientPolynomial {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → ℝ) : MvPolynomial S ℝ :=
  ∑ c, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (y c)) (b c)

theorem coefficientPolynomial_eval {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → ℝ) (x : S → ℝ) :
    MvPolynomial.eval x (coefficientPolynomial y b)=∑ c, b c*(∏ s, x s^y c s) := by
  simp only [coefficientPolynomial,map_sum,MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  rw [Finsupp.prod_fintype]
  · rfl
  · intro s; simp

/-- Equality of ordinary polynomial fields on the positive orthant is exactly
equality of their coefficient rows, for distinct natural-exponent complexes. -/
theorem positive_field_coefficients {C S : Type*} [Fintype C] [Fintype S]
    [DecidableEq C] [DecidableEq S] (y : C → S → ℕ) (hy : Function.Injective y)
    (b b' : C → ℝ) :
    (∀ x : S → ℝ, (∀ s, 0 < x s) →
      (∑ c, b c*(∏ s, x s^y c s))=∑ c, b' c*(∏ s, x s^y c s)) ↔ b=b' := by
  constructor
  · intro h
    have heq : coefficientPolynomial y b=coefficientPolynomial y b' := by
      apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite 0)
      intro x hx
      rw [coefficientPolynomial_eval,coefficientPolynomial_eval]
      exact h x (fun s => hx s (Set.mem_univ s))
    have hinj : Function.Injective (fun c => Finsupp.equivFunOnFinite.symm (y c)) :=
      Finsupp.equivFunOnFinite.symm.injective.comp hy
    funext c
    have hc := congrArg (fun P : MvPolynomial S ℝ => P.coeff (Finsupp.equivFunOnFinite.symm (y c))) heq
    simpa [coefficientPolynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hinj.eq_iff] using hc
  · rintro rfl x _
    rfl

noncomputable def naturalField {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (l : C → C → ℝ) (x : S → ℝ) (s : S) : ℝ :=
  ∑ c, ∑ t, l c t*(∏ k, x k^y c k)*((y t s : ℝ)-y c s)

theorem natural_field_coefficients {C S : Type*} [Fintype C] [Fintype S]
    [DecidableEq C] [DecidableEq S] (y : C → S → ℕ) (hy : Function.Injective y)
    (l : C → C → ℝ) (b : C → S → ℝ) :
    (∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ s,
      naturalField y l x s=∑ c, b c s*(∏ k, x k^y c k)) ↔
      ∀ c s, ∑ t, l c t*((y t s : ℝ)-y c s)=b c s := by
  have he : ∀ x s, naturalField y l x s=
      ∑ c, (∑ t, l c t*((y t s : ℝ)-y c s))*(∏ k, x k^y c k) := by
    intro x s
    unfold naturalField
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  constructor
  · intro h c s
    have hh := (positive_field_coefficients y hy
      (fun c => ∑ t, l c t*((y t s : ℝ)-y c s)) (fun c => b c s)).mp
        (fun x hx => by rw [← he]; exact h x hx s)
    exact congrFun hh c
  · intro h x _ s
    rw [he]
    simp_rw [h]

end SharedResourceRealizations
