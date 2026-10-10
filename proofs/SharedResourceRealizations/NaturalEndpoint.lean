module
public import proofs.SharedResourceRealizations.OrdinaryEndpoint

@[expose] public section

namespace SharedResourceRealizations

theorem exponents_injective {I : Type*} [DecidableEq I] :
    Function.Injective (exponents (I:=I)) := by
  intro c t h
  rcases c with ⟨i,k⟩ | k <;> rcases t with ⟨j,l⟩ | l
  · have hA := congrFun h (.inl (i,0))
    have hB := congrFun h (.inl (i,1))
    have hz := congrFun h (.inr 0)
    by_cases hij : i=j
    · subst j
      fin_cases k <;> fin_cases l <;> simp_all [exponents,privateExponents,privateZ]
    · fin_cases k <;> simp [exponents,privateExponents,Ne.symm hij] at hA hB
  · have hA := congrFun h (.inl (i,0))
    have hB := congrFun h (.inl (i,1))
    fin_cases k <;> simp [exponents,privateExponents] at hA hB
  · have hA := congrFun h (.inl (j,0))
    have hB := congrFun h (.inl (j,1))
    fin_cases l <;> simp [exponents,privateExponents] at hA hB
  · have hz := congrFun h (.inr 0)
    have hH := congrFun h (.inr 1)
    fin_cases k <;> fin_cases l <;> simp_all [exponents,sharedExponents]

def NaturalCertificate {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (m : C → ℝ) (l : C → C → ℝ) : Prop :=
  (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
  (∀ c, ∑ t, l c t*m c=∑ t, l t c*m t) ∧
  (∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ s,
    naturalField y l x s=∑ c, b c s*(∏ k, x k^y c k))

theorem natural_certificate_iff {C S : Type*} [Fintype C] [Fintype S]
    [DecidableEq C] [DecidableEq S] (y : C → S → ℕ) (hy : Function.Injective y)
    (b : C → S → ℝ) (m : C → ℝ) (l : C → C → ℝ) :
    NaturalCertificate y b m l ↔ OrdinaryCertificate (fun c s => (y c s : ℝ)) b m l := by
  unfold NaturalCertificate OrdinaryCertificate
  rw [natural_field_coefficients y hy]

def NaturalRealizableFor {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (b : Complex I → Species I → ℝ) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    Function.Injective (Sum.elim exponents z) ∧
      ∃ l : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ,
        NaturalCertificate (Sum.elim exponents z) (Sum.elim b (fun _ _ => 0)) (extendedActivity x z) l

def CoefficientRealizableFor {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (b : Complex I → Species I → ℝ) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    ∃ l : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ,
      OrdinaryCertificate (extendedComplexes z) (Sum.elim b (fun _ _ => 0)) (extendedActivity x z) l

theorem remove_self_loops {C S : Type*} [Fintype C] [DecidableEq C]
    (y b : C → S → ℝ) (q : C → C → ℝ) (h : BalancedRows y b q) :
    ∃ r : C → C → ℝ, (∀ c t, 0 ≤ r c t) ∧ (∀ c, r c c=0) ∧
      (∀ c, ∑ t, r c t=∑ t, r t c) ∧ (∀ c s, ∑ t, r c t*(y t s-y c s)=b c s) := by
  let r := fun c t => q c t-(if c=t then q c t else 0)
  refine ⟨r,?_,?_,?_,?_⟩
  · intro c t
    by_cases hc : c=t
    · simp [r,hc]
    · simpa [r,hc] using h.1 c t
  · intro c
    simp [r]
  · intro c
    simpa [r,Finset.sum_sub_distrib] using
      congrArg (fun a : ℝ => a-q c c) (h.2.1 c)
  · intro c s
    have he : ∀ t, r c t*(y t s-y c s)=q c t*(y t s-y c s) := by
      intro t
      by_cases hc : c=t
      · subst t; simp [r]
      · simp [r,hc]
    simp_rw [he]
    exact h.2.2 c s

theorem finite_natural_realizable {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (b : Complex I → Species I → ℝ) (l : Complex I → Complex I → ℝ)
    (h : OrdinaryCertificate complexes b (activity x) l) : NaturalRealizableFor x b := by
  let z : Fin 0 → Species I → ℕ := Fin.elim0
  let c : Complex I ⊕ Fin 0 → Complex I := Sum.elim id Fin.elim0
  have hy : Function.Injective (Sum.elim (exponents (I:=I)) z) := by
    intro u v huv
    cases u with
    | inr u => exact Fin.elim0 u
    | inl u => cases v with
      | inr v => exact Fin.elim0 v
      | inl v => exact congrArg Sum.inl (exponents_injective huv)
  have hc : OrdinaryCertificate (extendedComplexes z) (Sum.elim b (fun _ _ => 0))
      (extendedActivity x z) (fun u v => l (c u) (c v)) := by
    refine ⟨fun u v => h.1 _ _,fun u => h.2.1 _,?_,?_⟩
    · intro u
      cases u with
      | inl u => simpa [c,Fintype.sum_sum_type,extendedActivity] using h.2.2.1 u
      | inr u => exact Fin.elim0 u
    · intro u s
      cases u with
      | inl u => simpa [c,Fintype.sum_sum_type,extendedComplexes] using h.2.2.2 u s
      | inr u => exact Fin.elim0 u
  refine ⟨0,z,hy,fun u v => l (c u) (c v),?_⟩
  apply (natural_certificate_iff _ hy _ _ _).mpr
  have he : (fun u s => ((Sum.elim (exponents (I:=I)) z) u s : ℝ))=extendedComplexes z := by
    funext u s
    cases u <;> rfl
  rw [he]
  exact hc

/-- Standard ordinary field equality, with distinct integer-exponent complexes,
is equivalent to the coefficientwise certificate, including arbitrary auxiliaries. -/
theorem natural_realizable_iff_coefficients {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (hx : x.Positive) (b : Complex I → Species I → ℝ) :
    NaturalRealizableFor x b ↔ CoefficientRealizableFor x b := by
  have he : ∀ n (z : Fin n → Species I → ℕ),
      (fun u s => ((Sum.elim (exponents (I:=I)) z) u s : ℝ))=extendedComplexes z := by
    intro n z
    funext u s
    cases u <;> rfl
  constructor
  · rintro ⟨n,z,hy,l,hc⟩
    refine ⟨n,z,l,?_⟩
    have h := (natural_certificate_iff _ hy _ _ _).mp hc
    rw [he] at h
    exact h
  · rintro ⟨n,z,l,hc⟩
    obtain ⟨q,hn,hd,hb,hr⟩ := (ordinary_flux_equivalence _ _ _ (extendedActivity_positive x hx z)).mp ⟨l,hc⟩
    have hrow : ∀ c s, extendedActivity x z c*Sum.elim b (fun _ _ => 0) c s=
        Sum.elim (fun c s => activity x c*b c s) (fun _ _ => 0) c s := by
      intro c s
      cases c <;> simp [extendedActivity]
    have hh : BalancedRows (extendedComplexes z)
        (Sum.elim (fun c s => activity x c*b c s) (fun _ _ => 0)) q := by
      exact ⟨hn,hb,fun c s => by rw [hr,hrow]⟩
    obtain ⟨r,hr⟩ := source_reduction complexes (fun c s => activity x c*b c s)
      (fun j s => (z j s : ℝ)) q hh
    obtain ⟨r,hr⟩ := remove_self_loops complexes (fun c s => activity x c*b c s) r hr
    obtain ⟨l,hl⟩ := (ordinary_flux_equivalence complexes b (activity x) (activity_positive x hx)).mpr ⟨r,hr⟩
    exact finite_natural_realizable x b l hl

theorem natural_state_characterization {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (hp : p.Positive) (hx : x.Positive) :
    NaturalRealizableFor x (coefficient p) ↔ Stationary p x ∧
      ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  rw [natural_realizable_iff_coefficients x hx]
  exact ordinary_state_characterization p x hp hx

theorem natural_parameter_characterization {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    (∃ x : State I, x.Positive ∧ NaturalRealizableFor x (coefficient p)) ↔ EndpointTest p := by
  rw [← ordinary_parameter_characterization p hp]
  apply exists_congr
  intro x
  exact and_congr_right (fun hx => natural_realizable_iff_coefficients x hx (coefficient p))

theorem natural_ab_state_characterization {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (hp : p.Positive) (hx : x.Positive)
    (hsa : ∀ i j, 0 ≤ sa i j) (hsb : ∀ i j, 0 ≤ sb i j)
    (hda : ∀ i, sa i i=0) (hdb : ∀ i, sb i i=0) :
    NaturalRealizableFor x (abCoefficient p sa sb) ↔
      ABStationary p x (transferFlux sa x) (bTransferFlux sb x) ∧
        ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  rw [natural_realizable_iff_coefficients x hx]
  exact ordinary_ab_state_characterization p sa sb x hp hx hsa hsb hda hdb

end SharedResourceRealizations
