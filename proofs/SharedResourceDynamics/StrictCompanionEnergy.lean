module
public import proofs.SharedResourceDynamics.CompanionEnergy
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Push

@[expose] public section

namespace SharedResourceDynamics

noncomputable def companionStep (a b c d : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 1,x 2,x 3,-d*x 0-c*x 1-b*x 2-a*x 3]

theorem companion_step_matrix (a b c d : ℝ) (x : Fin 4 → ℝ) :
    companionStep a b c d x=(quarticCompanion a b c d).mulVec x := by
  funext i
  fin_cases i
  · simp [companionStep,quarticCompanion,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
  · simp [companionStep,quarticCompanion,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
  · simp [companionStep,quarticCompanion,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
  · simp [companionStep,quarticCompanion,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
    ring

noncomputable def companionOrbit (a b c d : ℝ) (x : Fin 4 → ℝ) : ℕ → (Fin 4 → ℝ)
  | 0 => x
  | k+1 => companionStep a b c d (companionOrbit a b c d x k)

noncomputable def companionOutput (a c : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  c*x 1+a*x 3

noncomputable def observationVector (a b c d : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => companionOutput a c (companionOrbit a b c d x k.val)

theorem observation_vector_matrix (a b c d : ℝ) (x : Fin 4 → ℝ) :
    observationVector a b c d x=(quarticObservation a b c d).mulVec x := by
  funext i
  fin_cases i <;>
    simp [observationVector,companionOutput,companionOrbit,companionStep,
      quarticObservation,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail] <;> ring

noncomputable def strictCompanionEnergy (a b c d : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 4,companionEnergy a b c d (companionOrbit a b c d x k.val)

noncomputable def strictCompanionDerivative (a b c d : ℝ) (x v : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 4,companionEnergyDerivative a b c d
    (companionOrbit a b c d x k.val) (companionOrbit a b c d v k.val)

theorem strict_companion_positive (a b c d : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d)
    (x : Fin 4 → ℝ) (hx : x ≠ 0) : 0 < strictCompanionEnergy a b c d x := by
  have hpos := companion_energy_positive a b c d ha hc hd hΔ x hx
  have hle := Finset.single_le_sum
    (f := fun k : Fin 4 => companionEnergy a b c d (companionOrbit a b c d x k.val))
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) =>
      companion_energy_nonneg a b c d ha hc hd hΔ (companionOrbit a b c d x k.val))
    (Finset.mem_univ (0 : Fin 4))
  exact hpos.trans_le (by simpa [strictCompanionEnergy,companionOrbit] using hle)

theorem companion_orbit_step (a b c d : ℝ) (x : Fin 4 → ℝ) (k : ℕ) :
    companionOrbit a b c d (companionStep a b c d x) k=
      companionStep a b c d (companionOrbit a b c d x k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [companionOrbit,ih]

theorem strict_companion_dissipation (a b c d : ℝ) (x : Fin 4 → ℝ) :
    strictCompanionDerivative a b c d x (companionStep a b c d x)=
      -2*(∑ k : Fin 4,(observationVector a b c d x k)^2) := by
  unfold strictCompanionDerivative
  simp_rw [companion_orbit_step,companion_step_matrix,companion_energy_dissipation]
  simp [observationVector,companionOutput,← Finset.mul_sum]

theorem observation_vector_ne_zero (a b c d : ℝ)
    (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d) (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    observationVector a b c d x ≠ 0 := by
  have hdet : (quarticObservation a b c d).det ≠ 0 :=
    (quartic_observation_det_positive a b c d hd hΔ).ne'
  have hunit : IsUnit (quarticObservation a b c d) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  rw [observation_vector_matrix]
  intro hz
  apply hx
  apply hinj
  simpa using hz

/-- The finite observability construction turns the semidefinite Hermite
identity into a strict quadratic Lyapunov identity. -/
theorem strict_companion_negative (a b c d : ℝ)
    (hd : 0 < d) (hΔ : 0 < a*b*c-c^2-a^2*d) (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    strictCompanionDerivative a b c d x (companionStep a b c d x) < 0 := by
  have hne := observation_vector_ne_zero a b c d hd hΔ x hx
  have hex : ∃ k : Fin 4,observationVector a b c d x k ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    funext k
    exact h k
  obtain ⟨k,hk⟩ := hex
  have hle := Finset.single_le_sum
    (f := fun j : Fin 4 => (observationVector a b c d x j)^2)
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      sq_nonneg (observationVector a b c d x j)) (Finset.mem_univ k)
  have hpos := (sq_pos_of_ne_zero hk).trans_le hle
  rw [strict_companion_dissipation]
  linarith

end SharedResourceDynamics
