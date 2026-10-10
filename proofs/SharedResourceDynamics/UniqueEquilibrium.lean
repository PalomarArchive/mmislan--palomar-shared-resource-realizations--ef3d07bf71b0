module
public import proofs.SharedResourceRealizations.ScalarMonotone
public import proofs.SharedResourceRealizations.ScalarReconstruction

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

theorem resourceCut_eq_zero_of_one_le {I : Type*} (p : Rates I)
    (hp : p.Positive) (hd : 1 ≤ p.d) : resourceCut p=0 := by
  unfold resourceCut
  apply max_eq_left
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos hp.2.1.le (by linarith)
  · exact mul_nonneg hp.2.2.1.le (by linarith [hp.2.2.2])

/-- A finite explicit bracket for the scalar residual; no realization budget
or supplied equilibrium is assumed. -/
theorem positive_residual_bracket {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (hd : 1 ≤ p.d) :
    ∃ Z : ℝ, 0 < Z ∧ 0 < residual p Z := by
  let S := ∑ i, reducedA p i 0
  let q := p.v*(1+2*p.d)/(2+p.d)
  have hS : 0 < S := Finset.sum_pos
    (fun i _ => reducedA_pos p hp i 0 le_rfl) Finset.univ_nonempty
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos (mul_pos hp.2.2.1 (by linarith [hp.2.2.2])) (by linarith [hp.2.2.2])
  let Z := 1+(S+1)/q
  have hZ1 : 1 < Z := by
    have hquot : 0 < (S+1)/q := by positivity
    dsimp [Z]
    linarith
  have hZ : 0 < Z := by linarith
  have hqZ : q*Z=q+S+1 := by dsimp [Z]; field_simp [hq.ne']; ring
  have hsq : Z ≤ Z^2 := by nlinarith
  have hqSq : S < q*Z^2 := by
    have hm := mul_le_mul_of_nonneg_left hsq hq.le
    linarith
  have hG : sharedG p Z=q*Z^2+p.u*(p.d-1)*Z/(2+p.d) := by
    dsimp [sharedG,q]
    ring
  have hnonneg : 0 ≤ p.u*(p.d-1)*Z/(2+p.d) :=
    div_nonneg (mul_nonneg (mul_nonneg hp.2.1.le (sub_nonneg.mpr hd)) hZ.le)
      (by linarith [hp.2.2.2])
  have hsum : (∑ i,reducedK p i Z) ≤ S := by
    apply Finset.sum_le_sum
    intro i _
    have hh := (private_current_strict p hp i 0 Z le_rfl hZ).le
    simpa only [reducedK,zero_mul,sub_zero] using hh
  refine ⟨Z,hZ,?_⟩
  dsimp [SharedResourceRealizations.residual]
  rw [hG]
  linarith

theorem exists_positive_residual_root {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (hd : 1 ≤ p.d) :
    ∃ z : ℝ, 0 < z ∧ residual p z=0 := by
  obtain ⟨Z,hZ,hRZ⟩ := positive_residual_bracket p hp hd
  have hc : ContinuousOn (residual p) (Set.Icc 0 Z) :=
    (residual_continuousOn p).mono (fun _ hz => hz.1)
  obtain ⟨z,hz,hr⟩ := intermediate_value_Icc hZ.le hc
    (show 0 ∈ Set.Icc (residual p 0) (residual p Z) from
      ⟨(residual_zero_negative p hp).le,hRZ.le⟩)
  have hzp : 0 < z := by
    by_contra h
    have hzero : z=0 := by linarith [hz.1]
    subst z
    linarith [residual_zero_negative p hp]
  exact ⟨z,hzp,hr⟩

/-- For every nonempty finite heterogeneous module family and removal d>=1,
the actual polynomial ODE has exactly one positive equilibrium. -/
theorem unique_positive_equilibrium {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (hd : 1 ≤ p.d) :
    ∃! x : State I, x.Positive ∧ Stationary p x := by
  obtain ⟨z,hz,hr⟩ := exists_positive_residual_root p hp hd
  refine ⟨scalarState p z,⟨scalarState_positive p hp z hz,
    (scalar_stationary_iff p hp z hz.le).mpr hr⟩,?_⟩
  intro y hy
  have hrec := stationary_reconstruction p hp y hy.1 hy.2
  have hyr : residual p y.z=0 := by
    apply (scalar_stationary_iff p hp y.z hy.1.2.1.le).mp
    rw [← hrec]
    exact hy.2
  have hcut := resourceCut_eq_zero_of_one_le p hp hd
  have hsame : y.z=z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := residual_strict p hp y.z z (by rw [hcut]; exact hy.1.2.1.le) hlt
      linarith
    · have h := residual_strict p hp z y.z (by rw [hcut]; exact hz.le) hgt
      linarith
  rw [hrec,hsame]

end SharedResourceDynamics
