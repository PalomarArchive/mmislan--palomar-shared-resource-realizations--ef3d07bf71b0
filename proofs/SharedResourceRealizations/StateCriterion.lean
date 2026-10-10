module
public import proofs.SharedResourceRealizations.SharedFlux
public import proofs.SharedResourceRealizations.ReservoirDual

@[expose] public section

namespace SharedResourceRealizations

def WeightedCertificate {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (m : Complex I → ℝ) (q : Complex I → Complex I → ℝ) : Prop :=
  (∀ i j, 0 ≤ q i j) ∧ (∀ i, q i i=0) ∧
  (∀ i, ∑ j, q i j=∑ j, q j i) ∧
  (∀ i k, ∑ j, q i j*(complexes j k-complexes i k)=m i*coefficient p i k)

noncomputable def extendedComplexes {I : Type*} [DecidableEq I] {n : ℕ}
    (z : Fin n → Species I → ℕ) : Complex I ⊕ Fin n → Species I → ℝ :=
  Sum.elim complexes (fun i k => (z i k : ℝ))
noncomputable def extendedRows {I : Type*} [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) : Complex I ⊕ Fin n → Species I → ℝ :=
  Sum.elim (fun c s => activity x c*coefficient p c s) (fun _ _ => 0)
def ExtendedCertificate {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ) : Prop :=
  (∀ i j, 0 ≤ q i j) ∧ (∀ i, q i i=0) ∧
  (∀ i, ∑ j, q i j=∑ j, q j i) ∧
  (∀ i k, ∑ j, q i j*(extendedComplexes z j k-extendedComplexes z i k)=extendedRows p x i k)
def RealizableAt {I : Type*} [Fintype I] [DecidableEq I] (p : Rates I) (x : State I) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    ∃ q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ, ExtendedCertificate p x z q
def DisguisedToric {I : Type*} [Fintype I] [DecidableEq I] (p : Rates I) : Prop :=
  ∃ x : State I, x.Positive ∧ RealizableAt p x

theorem extended_stationary {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : ExtendedCertificate p x z q) : Stationary p x := by
  have hd : ∀ s, sourceDerivative p x s=0 := by
    intro s
    have hz := DisguisedToricAssemblies.circulation_potential q
      (fun c => extendedComplexes z c s) hc.2.2.1
    simp_rw [hc.2.2.2] at hz
    have hh : (∑ c, activity x c*coefficient p c s)=0 := by
      simpa [Fintype.sum_sum_type,extendedRows] using hz
    rwa [coefficient_source] at hh
  refine ⟨fun i => ⟨?_,?_⟩,?_,?_⟩
  · have h := hd (.inl (i,0)); simpa [literal_source_adapter] using h
  · have h := hd (.inl (i,1)); simpa [literal_source_adapter] using h
  · have h := hd (.inr 0); simpa [literal_source_adapter] using h
  · have h := hd (.inr 1); simpa [literal_source_adapter] using h

theorem extended_projected_dual {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : ExtendedCertificate p x z q) (i : I)
    (h : Complex I → Fin 4 → ℝ) (P : Complex I → ℝ)
    (hs : ∀ c t, 0 ≤ (∑ k, h c k*(projected i t k-projected i c k))+P t-P c) :
    0 ≤ ∑ c, ∑ k, h c k*(activity x c*coefficient p c (projectionSpecies i k)) := by
  obtain ⟨H,Q,hHQ,hslack⟩ := DisguisedToricAssemblies.complete_supports
    (projected i) h P (fun j k => (z j (projectionSpecies i k) : ℝ)) hs
  have hslack' : ∀ c v, 0 ≤ (∑ k, H c k*
      (extendedComplexes z v (projectionSpecies i k)-extendedComplexes z c (projectionSpecies i k)))+Q v-Q c := by
    intro c v
    have hs0 := hslack c v
    cases c <;> cases v <;>
      simpa only [Sum.elim_inl,Sum.elim_inr,extendedComplexes,projected] using hs0
  have hnn := DisguisedToricAssemblies.supporting_dual_nonneg q
    (fun c k => extendedComplexes z c (projectionSpecies i k)) H
    (fun c k => extendedRows p x c (projectionSpecies i k)) Q
    hc.1 hc.2.2.1 (fun c k => hc.2.2.2 c (projectionSpecies i k)) hslack'
  have hh : ∀ c, H (.inl c)=h c := fun c => (hHQ c).1
  simpa [Fintype.sum_sum_type,extendedRows,hh] using hnn

theorem extended_necessary {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : Rates I) (x : State I) (z : Fin n → Species I → ℕ)
    (q : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ)
    (hc : ExtendedCertificate p x z q) :
    Stationary p x ∧ ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i := by
  have hst := extended_stationary p x z q hc
  refine ⟨hst,fun i => ?_⟩
  have hK := extended_projected_dual p x z q hc i currentH (currentP i) (current_support i)
  have hJ := extended_projected_dual p x z q hc i
    (fun c => reservoirH (projectionIndex i c)) (fun c => reservoirP (projectionIndex i c))
    (reservoir_support i)
  rw [current_evaluation] at hK
  rw [reservoir_evaluation p x i hst] at hJ
  exact ⟨hK,by linarith⟩

noncomputable def stateData {I : Type*} (p : Rates I) (x : State I) : FluxData I :=
  ⟨p.a,p.b,p.e,x.A,x.B,(fun i => x.A i^2),(fun i => x.B i*x.z),
    p.u*x.z,p.v*x.z^2,x.H,p.d⟩

theorem stateData_balanced {I : Type*} [Fintype I] (p : Rates I) (x : State I)
    (hs : Stationary p x) : (stateData p x).Balanced := by
  refine ⟨fun i => ⟨?_,?_⟩,?_⟩
  · have h := (hs.1 i).1
    dsimp [fA] at h
    dsimp [stateData,K,J]
    linarith
  · have h := (hs.1 i).2
    dsimp [fB] at h
    dsimp [stateData,K,J]
    linarith
  · have h := hs.2.1
    dsimp [fZ] at h
    simpa [stateData,K] using (show (∑ i, (x.A i-x.B i*x.z))=p.u*x.z+2*(p.v*x.z^2)-3*x.H by linarith)

theorem stateData_admissible {I : Type*} [Fintype I] (p : Rates I) (x : State I)
    (hp : p.Positive) (hx : x.Positive) (hs : Stationary p x)
    (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z) (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) :
    (stateData p x).Admissible := by
  refine ⟨fun i => ⟨(hp.1 i).1.le,(hp.1 i).2.1.le,(hp.1 i).2.2.le,
    (hx.1 i).2.le,sq_nonneg _,mul_nonneg (hx.1 i).2.le hx.2.1.le,hK i,hJ i⟩,
    mul_nonneg hp.2.1.le hx.2.1.le,mul_nonneg hp.2.2.1.le (sq_nonneg _),
    hx.2.2.le,hp.2.2.2.le,?_⟩
  have hh := hs.2.2
  dsimp [fH] at hh
  dsimp [stateData]
  linarith

theorem stateData_rows {I : Type*} [DecidableEq I] (p : Rates I) (x : State I)
    (c : Complex I) (s : Species I) :
    weightedRows (stateData p x) c s=activity x c*coefficient p c s := by
  rcases c with ⟨i,k⟩ | k <;> rcases s with ⟨j,l⟩ | l
  · by_cases h : i=j <;> fin_cases k <;> fin_cases l <;>
      simp [weightedRows,stateData,activity,coefficient,h] <;> ring
  · fin_cases k <;> fin_cases l <;> simp [weightedRows,stateData,activity,coefficient]
  · fin_cases k <;> fin_cases l <;> simp [weightedRows,stateData,activity,coefficient]
  · fin_cases k <;> fin_cases l <;> simp [weightedRows,stateData,activity,coefficient] <;> ring

theorem edgeSource_ne_target {I : Type*} (r : FluxEdge I) : edgeSource r ≠ edgeTarget r := by
  rcases r with ⟨i,k⟩ | k <;> fin_cases k <;> simp [edgeSource,edgeTarget,Fin.ext_iff]

theorem state_flux_certificate {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (hp : p.Positive) (hx : x.Positive) (hs : Stationary p x)
    (hK : ∀ i, 0 ≤ x.A i-x.B i*x.z) (hJ : ∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) :
    WeightedCertificate p (activity x) (flux (stateData p x)) := by
  have hb := stateData_balanced p x hs
  have ha := stateData_admissible p x hp hx hs hK hJ
  refine ⟨edgeMatrix_nonneg _ _ _ (edgeFlux_nonneg _ hb ha),
    edgeMatrix_diag _ _ _ edgeSource_ne_target,flux_balanced _ hb,?_⟩
  intro c s
  rw [flux_drift _ hb ha.2.2.2.2.2,stateData_rows]

end SharedResourceRealizations
