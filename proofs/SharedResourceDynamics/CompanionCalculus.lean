module
public import proofs.SharedResourceDynamics.StrictCompanionEnergy
public import proofs.SharedResourceDynamics.QuadraticCoercivity
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace SharedResourceDynamics

theorem companion_step_smul (a b c d r : ℝ) (x : Fin 4 → ℝ) :
    companionStep a b c d (r • x)=r • companionStep a b c d x := by
  funext i
  fin_cases i
  · simp [companionStep,smul_eq_mul]
  · simp [companionStep,smul_eq_mul]
  · simp [companionStep,smul_eq_mul]
  · simp [companionStep,smul_eq_mul]
    ring

theorem companion_orbit_smul (a b c d r : ℝ) (x : Fin 4 → ℝ) (k : ℕ) :
    companionOrbit a b c d (r • x) k=r • companionOrbit a b c d x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [companionOrbit,ih,companion_step_smul]; rfl

theorem companion_energy_smul (a b c d r : ℝ) (x : Fin 4 → ℝ) :
    companionEnergy a b c d (r • x)=r^2*companionEnergy a b c d x := by
  simp [companionEnergy,smul_eq_mul]
  ring

theorem strict_companion_smul (a b c d r : ℝ) (x : Fin 4 → ℝ) :
    strictCompanionEnergy a b c d (r • x)=r^2*strictCompanionEnergy a b c d x := by
  unfold strictCompanionEnergy
  simp_rw [companion_orbit_smul,companion_energy_smul]
  exact (Finset.mul_sum _ _ _).symm

theorem continuous_companion_step (a b c d : ℝ) : Continuous (companionStep a b c d) := by
  unfold companionStep
  fun_prop

theorem continuous_companion_orbit (a b c d : ℝ) (k : ℕ) :
    Continuous (fun x => companionOrbit a b c d x k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact (continuous_companion_step a b c d).comp ih

theorem continuous_companion_energy (a b c d : ℝ) : Continuous (companionEnergy a b c d) := by
  unfold companionEnergy
  fun_prop

theorem continuous_strict_companion (a b c d : ℝ) : Continuous (strictCompanionEnergy a b c d) :=
  continuous_finsetSum _ (fun k _ => (continuous_companion_energy a b c d).comp
    (continuous_companion_orbit a b c d k.val))

theorem continuous_observation (a b c d : ℝ) : Continuous (observationVector a b c d) := by
  apply continuous_pi
  intro k
  exact ((continuous_apply 1).const_mul c |>.add ((continuous_apply 3).const_mul a)).comp
    (continuous_companion_orbit a b c d k.val)

theorem observation_smul (a b c d r : ℝ) (x : Fin 4 → ℝ) :
    observationVector a b c d (r • x)=r • observationVector a b c d x := by
  funext k
  simp [observationVector,companionOutput,companion_orbit_smul,smul_eq_mul]
  ring

theorem continuous_strict_dissipation (a b c d : ℝ) :
    Continuous (fun x => strictCompanionDerivative a b c d x (companionStep a b c d x)) := by
  simp_rw [strict_companion_dissipation]
  apply Continuous.const_mul
  exact continuous_finsetSum _ (fun k _ =>
    ((continuous_apply k).comp (continuous_observation a b c d)).pow 2)

theorem strict_dissipation_smul (a b c d r : ℝ) (x : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d (r • x) (companionStep a b c d (r • x))=
      r^2*strictCompanionDerivative a b c d x (companionStep a b c d x) := by
  simp_rw [strict_companion_dissipation,observation_smul,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [← Finset.mul_sum]
  ring

/-- Genuine norm bounds and a strict linear decay margin for the companion
system, derived entirely from the coefficient inequalities. -/
theorem strict_companion_norm_bounds (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d) :
    ∃ m M q : ℝ,0 < m ∧ 0 < M ∧ 0 < q ∧ ∀ x : Fin 4 → ℝ,
      m*‖x‖^2 ≤ strictCompanionEnergy a b c d x ∧
      strictCompanionEnergy a b c d x ≤ M*‖x‖^2 ∧
      strictCompanionDerivative a b c d x (companionStep a b c d x) ≤ -q*‖x‖^2 := by
  obtain ⟨m,M,hm,hM,hbounds⟩ := positive_quadratic_bounds (strictCompanionEnergy a b c d)
    (continuous_strict_companion a b c d) (strict_companion_smul a b c d)
    (strict_companion_positive a b c d ha hc hd hΔ)
  obtain ⟨q,hq,hdecay⟩ := negative_quadratic_bound
    (fun x => strictCompanionDerivative a b c d x (companionStep a b c d x))
    (continuous_strict_dissipation a b c d) (strict_dissipation_smul a b c d)
    (strict_companion_negative a b c d hd hΔ)
  exact ⟨m,M,q,hm,hM,hq,fun x => ⟨(hbounds x).1,(hbounds x).2,hdecay x⟩⟩

theorem hasDerivWithinAt_companion_step (a b c d : ℝ) {S : Set ℝ} {t : ℝ}
    {x : ℝ → (Fin 4 → ℝ)} {v : Fin 4 → ℝ} (hx : HasDerivWithinAt x v S t) :
    HasDerivWithinAt (fun s => companionStep a b c d (x s)) (companionStep a b c d v) S t := by
  have h := hasDerivWithinAt_pi.mp hx
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact h 1
  · exact h 2
  · exact h 3
  · have hlast := ((((h 0).const_mul (-d)).sub ((h 1).const_mul c)).sub
        ((h 2).const_mul b)).sub ((h 3).const_mul a)
    convert hlast using 1
    · funext r
      simp [companionStep]
    · simp [companionStep]

theorem hasDerivWithinAt_companion_orbit (a b c d : ℝ) {S : Set ℝ} {t : ℝ}
    {x : ℝ → (Fin 4 → ℝ)} {v : Fin 4 → ℝ} (hx : HasDerivWithinAt x v S t) (k : ℕ) :
    HasDerivWithinAt (fun s => companionOrbit a b c d (x s) k)
      (companionOrbit a b c d v k) S t := by
  induction k with
  | zero => exact hx
  | succ k ih => exact hasDerivWithinAt_companion_step a b c d ih

theorem hasDerivWithinAt_companion_energy (a b c d : ℝ) {S : Set ℝ} {t : ℝ}
    {x : ℝ → (Fin 4 → ℝ)} {v : Fin 4 → ℝ} (hx : HasDerivWithinAt x v S t) :
    HasDerivWithinAt (fun s => companionEnergy a b c d (x s))
      (companionEnergyDerivative a b c d (x t) v) S t := by
  have h := hasDerivWithinAt_pi.mp hx
  have hsum := (((((((h 0).pow 2).const_mul (c*d)).add
    (((h 0).mul (h 2)).const_mul (2*a*d))).add
    (((h 2).pow 2).const_mul (a*b-c))).add
    (((h 1).pow 2).const_mul (b*c-a*d))).add
    (((h 1).mul (h 3)).const_mul (2*c))).add (((h 3).pow 2).const_mul a)
  convert hsum using 1
  · funext s
    dsimp [companionEnergy]
    ring
  · dsimp [companionEnergyDerivative]
    ring

theorem hasDerivWithinAt_strict_companion (a b c d : ℝ) {S : Set ℝ} {t : ℝ}
    {x : ℝ → (Fin 4 → ℝ)} {v : Fin 4 → ℝ} (hx : HasDerivWithinAt x v S t) :
    HasDerivWithinAt (fun s => strictCompanionEnergy a b c d (x s))
      (strictCompanionDerivative a b c d (x t) v) S t :=
  HasDerivWithinAt.fun_sum (fun k _ => hasDerivWithinAt_companion_energy a b c d
    (hasDerivWithinAt_companion_orbit a b c d hx k.val))

end SharedResourceDynamics
