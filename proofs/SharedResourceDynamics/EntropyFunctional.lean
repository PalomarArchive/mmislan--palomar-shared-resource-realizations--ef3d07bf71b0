module
public import proofs.SharedResourceDynamics.EntropyCoordinates

@[expose] public section

namespace SharedResourceDynamics
open Set

noncomputable def relativeEntropyTerm (xref x : ℝ) : ℝ :=
  x*(Real.log x-Real.log xref)-x+xref

noncomputable def relativeEntropy {S : Type*} [Fintype S] (xref x : S → ℝ) : ℝ :=
  ∑ s,relativeEntropyTerm (xref s) (x s)

theorem relative_entropy_term_nonneg (xref x : ℝ) (href : 0 < xref) (hx : 0 < x) :
    0 ≤ relativeEntropyTerm xref x := by
  have h := Real.log_le_sub_one_of_pos (div_pos href hx)
  rw [Real.log_div href.ne' hx.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx.le
  have hcancel : x*(xref/x-1)=xref-x := by
    field_simp [hx.ne']
  rw [hcancel] at hm
  unfold relativeEntropyTerm
  nlinarith

theorem relative_entropy_term_positive (xref x : ℝ)
    (href : 0 < xref) (hx : 0 < x) (hne : x ≠ xref) :
    0 < relativeEntropyTerm xref x := by
  have hratio : xref/x ≠ 1 := by
    intro h
    apply hne
    have h' := (div_eq_one_iff_eq hx.ne').mp h
    exact h'.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos href hx) hratio
  rw [Real.log_div href.ne' hx.ne'] at h
  have hm := mul_lt_mul_of_pos_left h hx
  have hcancel : x*(xref/x-1)=xref-x := by
    field_simp [hx.ne']
  rw [hcancel] at hm
  unfold relativeEntropyTerm
  nlinarith

theorem relative_entropy_nonneg {S : Type*} [Fintype S] (xref x : S → ℝ)
    (href : ∀ s,0 < xref s) (hx : ∀ s,0 < x s) : 0 ≤ relativeEntropy xref x :=
  Finset.sum_nonneg (fun s _ => relative_entropy_term_nonneg _ _ (href s) (hx s))

theorem relative_entropy_positive {S : Type*} [Fintype S] (xref x : S → ℝ)
    (href : ∀ s,0 < xref s) (hx : ∀ s,0 < x s) (hne : x ≠ xref) :
    0 < relativeEntropy xref x := by
  classical
  obtain ⟨s,hs⟩ : ∃ s,x s ≠ xref s := by
    by_contra! h
    exact hne (funext h)
  have hpos := relative_entropy_term_positive _ _ (href s) (hx s) hs
  exact hpos.trans_le (Finset.single_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset S)) =>
      relative_entropy_term_nonneg _ _ (href i) (hx i)) (Finset.mem_univ s))

@[simp] theorem relative_entropy_self {S : Type*} [Fintype S] (xref : S → ℝ) :
    relativeEntropy xref xref=0 := by
  simp [relativeEntropy,relativeEntropyTerm]

theorem relative_entropy_term_derivative (xref x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (relativeEntropyTerm xref) (Real.log x-Real.log xref) x := by
  have h := (((hasDerivAt_id x).mul ((Real.hasDerivAt_log hx).sub_const (Real.log xref))).sub
    (hasDerivAt_id x)).add_const xref
  convert h using 1
  · funext y
    rfl
  · simp [hx]

theorem relative_entropy_curve_derivative {S : Type*} [Fintype S]
    (xref : S → ℝ) (X : ℝ → (S → ℝ)) (v : S → ℝ) (s : Set ℝ) (t : ℝ)
    (hx : ∀ i,0 < X t i) (hd : HasDerivWithinAt X v s t) :
    HasDerivWithinAt (fun r => relativeEntropy xref (X r))
      (∑ i,logDisplacement xref (X t) i*v i) s t := by
  unfold relativeEntropy
  simpa only [logDisplacement,Function.comp_def] using
    HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (relative_entropy_term_derivative (xref i) (X t i) (hx i).ne').comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.mp hd i))

theorem continuousAt_relative_entropy {S : Type*} [Fintype S]
    (xref x : S → ℝ) (hx : ∀ s,0 < x s) : ContinuousAt (relativeEntropy xref) x := by
  unfold relativeEntropy relativeEntropyTerm
  apply tendsto_finsetSum (Finset.univ : Finset S)
  intro s _
  have heval : ContinuousAt (fun y : S → ℝ => y s) x :=
    (continuous_apply s).continuousAt
  have hlog : ContinuousAt (fun y : S → ℝ => Real.log (y s)) x :=
    heval.log (hx s).ne'
  exact ((heval.mul (hlog.sub continuousAt_const)).sub heval).add continuousAt_const

end SharedResourceDynamics
