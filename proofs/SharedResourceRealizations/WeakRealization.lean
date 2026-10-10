module
public import proofs.SharedResourceRealizations.StateCriterion

@[expose] public section

namespace SharedResourceRealizations

noncomputable def kappa {I : Type*} (p : Rates I) (i : I) : ℝ :=
  p.e i*p.b i/(2*(1+p.e i))
noncomputable def weakH {I : Type*} [Fintype I] (p : Rates I) : ℝ :=
  (∑ i, kappa p i)/(2*p.d)
noncomputable def weakData {I : Type*} [Fintype I] (p : Rates I) : FluxData I :=
  ⟨p.a,p.b,p.e,(fun i => p.a i+kappa p i),p.b,
    (fun i => p.b i-kappa p i/p.e i),p.a,
    weakH p,(1+p.d)*weakH p,weakH p,p.d⟩
noncomputable def weakActivity {I : Type*} [Fintype I] (p : Rates I) : Complex I → ℝ :=
  Sum.elim (fun ik => (![p.a ik.1+kappa p ik.1,p.b ik.1,p.a ik.1,
    p.b ik.1-kappa p ik.1/p.e ik.1] : Fin 4 → ℝ) ik.2)
    (![1,weakH p/p.u,weakH p,(1+p.d)*weakH p/p.v])

theorem kappa_bounds {I : Type*} (p : Rates I) (hp : p.Positive) (i : I) :
    0 < kappa p i ∧ kappa p i < p.b i ∧ kappa p i < p.e i*p.b i := by
  have he := (hp.1 i).2.2
  have hb := (hp.1 i).2.1
  have hd : 0 < 2*(1+p.e i) := by positivity
  refine ⟨div_pos (mul_pos he hb) hd,?_,?_⟩
  · apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_pos he hb]
  · apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_pos he hb,mul_pos (mul_pos he hb) he]

theorem weakData_J {I : Type*} [Fintype I] (p : Rates I) (hp : p.Positive) (i : I) :
    J (weakData p) i=kappa p i := by
  dsimp [J,weakData]
  field_simp [(hp.1 i).2.2.ne']
  ring

theorem weakData_K {I : Type*} [Fintype I] (p : Rates I) (i : I) :
    K (weakData p) i=kappa p i := by dsimp [K,weakData]; ring

theorem weakH_pos {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) (hp : p.Positive) :
    0 < weakH p := by
  apply div_pos
  · exact Finset.sum_pos (fun i _ => (kappa_bounds p hp i).1) Finset.univ_nonempty
  · exact mul_pos (by norm_num) hp.2.2.2

theorem weakData_balanced {I : Type*} [Fintype I] (p : Rates I) (hp : p.Positive) :
    (weakData p).Balanced := by
  refine ⟨fun i => ?_,?_⟩
  · rw [weakData_K,weakData_J p hp]
    dsimp [weakData]
    constructor <;> ring
  · simp_rw [weakData_K]
    dsimp [weakData,weakH]
    field_simp [hp.2.2.2.ne']
    ring

theorem weakData_admissible {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) : (weakData p).Admissible := by
  have hH := weakH_pos p hp
  refine ⟨fun i => ?_,hH.le,?_,hH.le,hp.2.2.2.le,?_⟩
  · have hk := kappa_bounds p hp i
    have hT : 0 < p.b i-kappa p i/p.e i := by
      have h : kappa p i/p.e i < p.b i :=
        (div_lt_iff₀ (hp.1 i).2.2).mpr (by simpa [mul_comm] using hk.2.2)
      linarith
    rw [weakData_K,weakData_J p hp]
    exact ⟨(hp.1 i).1.le,(hp.1 i).2.1.le,(hp.1 i).2.2.le,
      (hp.1 i).2.1.le,hT.le,(hp.1 i).1.le,hk.1.le,hk.2.1.le⟩
  · dsimp [weakData]; exact mul_nonneg (by linarith [hp.2.2.2]) hH.le
  · dsimp [weakData]; ring

theorem weakActivity_pos {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) : ∀ c, 0 < weakActivity p c := by
  intro c
  have hH := weakH_pos p hp
  rcases c with ⟨i,k⟩ | k
  · have hk := kappa_bounds p hp i
    have hT : kappa p i/p.e i < p.b i :=
      (div_lt_iff₀ (hp.1 i).2.2).mpr (by simpa [mul_comm] using hk.2.2)
    fin_cases k <;> simp [weakActivity] <;> linarith [(hp.1 i).1,(hp.1 i).2.1]
  · fin_cases k <;> simp [weakActivity]
    · exact div_pos hH hp.2.1
    · exact hH
    · exact div_pos (mul_pos (by linarith [hp.2.2.2]) hH) hp.2.2.1

theorem weakData_rows {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (c : Complex I) (s : Species I) :
    weightedRows (weakData p) c s=weakActivity p c*coefficient p c s := by
  rcases c with ⟨i,k⟩ | k <;> rcases s with ⟨j,l⟩ | l
  · by_cases h : i=j <;> fin_cases k <;> fin_cases l <;>
      simp [weightedRows,weakData,weakActivity,coefficient,h] <;> ring
  · fin_cases k <;> fin_cases l <;> simp [weightedRows,weakData,weakActivity,coefficient]
  · fin_cases k <;> fin_cases l <;> simp [weightedRows,weakData,weakActivity,coefficient]
  · fin_cases k <;> fin_cases l <;> simp [weightedRows,weakData,weakActivity,coefficient] <;>
      field_simp [hp.2.1.ne',hp.2.2.1.ne']

theorem weak_flux_certificate {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    WeightedCertificate p (weakActivity p) (flux (weakData p)) := by
  have hb := weakData_balanced p hp
  have ha := weakData_admissible p hp
  refine ⟨edgeMatrix_nonneg _ _ _ (edgeFlux_nonneg _ hb ha),
    edgeMatrix_diag _ _ _ edgeSource_ne_target,flux_balanced _ hb,?_⟩
  intro c s
  rw [flux_drift _ hb ha.2.2.2.2.2,weakData_rows p hp]

end SharedResourceRealizations
