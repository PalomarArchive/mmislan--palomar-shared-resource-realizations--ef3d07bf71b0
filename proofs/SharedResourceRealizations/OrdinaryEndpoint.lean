module
public import proofs.SharedResourceRealizations.OrdinaryBridge
public import proofs.SharedResourceRealizations.ABTransferCriterion
public import proofs.SharedResourceRealizations.ParameterCriterion

@[expose] public section

namespace SharedResourceRealizations

noncomputable def extendedActivity {I : Type*} [Fintype I] {n : ℕ}
    (x : State I) (z : Fin n → Species I → ℕ) : Complex I ⊕ Fin n → ℝ :=
  Sum.elim (activity x) (fun j => ∏ s, coordinates x s^z j s)

theorem coordinates_positive {I : Type*} (x : State I) (hx : x.Positive) :
    ∀ s, 0 < coordinates x s := by
  intro s
  rcases s with ⟨i,k⟩ | k
  · fin_cases k
    · simpa [coordinates] using (hx.1 i).1
    · simpa [coordinates] using (hx.1 i).2
  · fin_cases k
    · simpa [coordinates] using hx.2.1
    · simpa [coordinates] using hx.2.2

theorem extendedActivity_positive {I : Type*} [Fintype I] {n : ℕ}
    (x : State I) (hx : x.Positive) (z : Fin n → Species I → ℕ) :
    ∀ c, 0 < extendedActivity x z c := by
  intro c
  cases c with
  | inl c => exact activity_positive x hx c
  | inr j => exact Finset.prod_pos (fun s _ => pow_pos (coordinates_positive x hx s) _)

def OrdinaryRealizableAt {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    ∃ l : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ,
      OrdinaryCertificate (extendedComplexes z) (Sum.elim (coefficient p) (fun _ _ => 0))
        (extendedActivity x z) l

theorem ordinary_realizable_iff {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (hx : x.Positive) : OrdinaryRealizableAt p x ↔ RealizableAt p x := by
  have hrow : ∀ n (z : Fin n → Species I → ℕ) c s,
      extendedActivity x z c*Sum.elim (coefficient p) (fun _ _ => 0) c s=extendedRows p x c s := by
    intro n z c s
    cases c <;> simp [extendedActivity,extendedRows]
  unfold OrdinaryRealizableAt RealizableAt
  apply exists_congr
  intro n
  apply exists_congr
  intro z
  rw [ordinary_flux_equivalence _ _ _ (extendedActivity_positive x hx z)]
  simp only [ExtendedCertificate,hrow]

theorem ordinary_state_characterization {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (hp : p.Positive) (hx : x.Positive) :
    OrdinaryRealizableAt p x ↔ Stationary p x ∧
      ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  rw [ordinary_realizable_iff p x hx,shared_state_characterization p x hp hx]

theorem ordinary_parameter_characterization {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    (∃ x : State I, x.Positive ∧ OrdinaryRealizableAt p x) ↔ EndpointTest p := by
  rw [← shared_parameter_characterization p hp]
  unfold DisguisedToric
  apply exists_congr
  intro x
  exact and_congr_right (fun hx => ordinary_realizable_iff p x hx)

def ABOrdinaryRealizableAt {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    ∃ l : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ,
      OrdinaryCertificate (extendedComplexes z) (Sum.elim (abCoefficient p sa sb) (fun _ _ => 0))
        (extendedActivity x z) l

theorem ab_ordinary_realizable_iff {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (hx : x.Positive) :
    ABOrdinaryRealizableAt p sa sb x ↔ ABRealizableAt p x (transferFlux sa x) (bTransferFlux sb x) := by
  have hrow : ∀ n (z : Fin n → Species I → ℕ) c s,
      extendedActivity x z c*Sum.elim (abCoefficient p sa sb) (fun _ _ => 0) c s=
        Sum.elim (abTransferRows p x (transferFlux sa x) (bTransferFlux sb x)) (fun _ _ => 0) c s := by
    intro n z c s
    cases c with
    | inl c => exact (ab_transferRows_activity p sa sb x c s).symm
    | inr j => simp [extendedActivity]
  unfold ABOrdinaryRealizableAt ABRealizableAt
  apply exists_congr
  intro n
  apply exists_congr
  intro z
  rw [ordinary_flux_equivalence _ _ _ (extendedActivity_positive x hx z)]
  simp only [ABExtendedCertificate,hrow]

theorem ordinary_ab_state_characterization {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (hp : p.Positive) (hx : x.Positive)
    (hsa : ∀ i j, 0 ≤ sa i j) (hsb : ∀ i j, 0 ≤ sb i j)
    (hda : ∀ i, sa i i=0) (hdb : ∀ i, sb i i=0) :
    ABOrdinaryRealizableAt p sa sb x ↔ ABStationary p x (transferFlux sa x) (bTransferFlux sb x) ∧
      ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  rw [ab_ordinary_realizable_iff p sa sb x hx]
  exact ab_state_characterization p x _ _ hp hx
    (fun i j => mul_nonneg (hsa i j) (hx.1 i).1.le)
    (fun i j => mul_nonneg (hsb i j) (hx.1 i).2.le)
    (fun i => by simp [transferFlux,hda i]) (fun i => by simp [bTransferFlux,hdb i])

end SharedResourceRealizations
