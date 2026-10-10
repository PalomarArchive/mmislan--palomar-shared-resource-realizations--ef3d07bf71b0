module
public import proofs.SharedResourceDynamics.QuadraticCoercivity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharedResourceDynamics

/-- Algebraic bilinearity follows from symmetry and linearity in the first
argument. This constructor is used for the explicit block-energy derivative. -/
def curriedBilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V → V → ℝ) (hsym : ∀ x y,D x y=D y x)
    (hadd : ∀ x y v,D (x+y) v=D x v+D y v)
    (hsmul : ∀ r x v,D (r • x) v=r*D x v) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := D x
      map_add' y z := by rw [hsym x (y+z),hadd,hsym y x,hsym z x]
      map_smul' r y := by
        rw [hsym x (r • y),hsmul,hsym y x]
        simp only [RingHom.id_apply,smul_eq_mul] }
  map_add' x y := by ext v; exact hadd x y v
  map_smul' r x := by ext v; exact hsmul r x v

/-- Both conversions use finite-dimensional automatic continuity, with the
codomain of the outer map carrying the actual operator norm. -/
noncomputable def finiteBilinearCLM {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap.comp B)

@[simp] theorem finite_bilinear_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) :
    finiteBilinearCLM B x y=B x y := rfl

structure StrictBilinearEnergy (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] V) where
  form : V →L[ℝ] V →L[ℝ] ℝ
  symmetric : ∀ x y,form x y=form y x
  positive : ∀ x,x ≠ 0 → 0 < form x x
  negative : ∀ x,x ≠ 0 → form x (J x) < 0

namespace StrictBilinearEnergy
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V →L[ℝ] V}

noncomputable def energy (H : StrictBilinearEnergy V J) (x : V) : ℝ :=
  (1/2:ℝ)*H.form x x

theorem energy_positive (H : StrictBilinearEnergy V J) (x : V) (hx : x ≠ 0) :
    0 < H.energy x := mul_pos (by norm_num) (H.positive x hx)

theorem energy_smul (H : StrictBilinearEnergy V J) (r : ℝ) (x : V) :
    H.energy (r • x)=r^2*H.energy x := by
  simp only [energy,map_smul,smul_apply,smul_eq_mul]
  ring

theorem continuous_energy (H : StrictBilinearEnergy V J) : Continuous H.energy :=
  (H.form.continuous.clm_apply continuous_id).const_mul (1/2:ℝ)

theorem continuous_dissipation (H : StrictBilinearEnergy V J) :
    Continuous (fun x => H.form x (J x)) := H.form.continuous.clm_apply J.continuous

theorem dissipation_smul (H : StrictBilinearEnergy V J) (r : ℝ) (x : V) :
    H.form (r • x) (J (r • x))=r^2*H.form x (J x) := by
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem norm_bounds [FiniteDimensional ℝ V] [Nontrivial V] (H : StrictBilinearEnergy V J) :
    ∃ m M q : ℝ,0 < m ∧ 0 < M ∧ 0 < q ∧ ∀ x,
      m*‖x‖^2 ≤ H.energy x ∧ H.energy x ≤ M*‖x‖^2 ∧ H.form x (J x) ≤ -q*‖x‖^2 := by
  obtain ⟨m,M,hm,hM,hbounds⟩ := positive_quadratic_bounds H.energy H.continuous_energy
    H.energy_smul H.energy_positive
  obtain ⟨q,hq,hdecay⟩ := negative_quadratic_bound (fun x => H.form x (J x))
    H.continuous_dissipation H.dissipation_smul H.negative
  exact ⟨m,M,q,hm,hM,hq,fun x => ⟨(hbounds x).1,(hbounds x).2,hdecay x⟩⟩

theorem remainder_bound (H : StrictBilinearEnergy V J) (x r : V) :
    |H.form x r| ≤ ‖H.form‖*‖x‖*‖r‖ := by
  calc
    |H.form x r|=‖H.form x r‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖H.form x‖*‖r‖ := (H.form x).le_opNorm r
    _ ≤ (‖H.form‖*‖x‖)*‖r‖ :=
      mul_le_mul_of_nonneg_right (H.form.le_opNorm x) (norm_nonneg r)

theorem hasDerivWithinAt_energy (H : StrictBilinearEnergy V J) {S : Set ℝ} {t : ℝ}
    {x : ℝ → V} {v : V} (hx : HasDerivWithinAt x v S t) :
    HasDerivWithinAt (fun s => H.energy (x s)) (H.form (x t) v) S t := by
  have hform := H.form.hasFDerivAt.comp_hasDerivWithinAt t hx
  have h := (hform.clm_apply hx).const_mul (1/2:ℝ)
  have heq : (1/2:ℝ)*(H.form v (x t)+H.form (x t) v)=H.form (x t) v := by
    rw [H.symmetric v (x t)]
    ring
  have hh : HasDerivWithinAt (fun s => H.energy (x s))
      ((1/2:ℝ)*(H.form v (x t)+H.form (x t) v)) S t := h
  rw [heq] at hh
  exact hh

end StrictBilinearEnergy
end SharedResourceDynamics
