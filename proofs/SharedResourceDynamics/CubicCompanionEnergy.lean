module
public import Mathlib

@[expose] public section

namespace SharedResourceDynamics

noncomputable def cubicCompanion (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,1,0;0,0,1;-c,-b,-a]

noncomputable def cubicStep (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1,x 2,-c*x 0-b*x 1-a*x 2]

noncomputable def cubicEnergy (a b c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  b*c*(x 0)^2+(a*b-c)*(x 1)^2+a*(x 2)^2+2*c*x 0*x 2

noncomputable def cubicEnergyDerivative (a b c : ℝ) (x v : Fin 3 → ℝ) : ℝ :=
  2*(b*c*x 0*v 0+(a*b-c)*x 1*v 1+a*x 2*v 2+c*(x 0*v 2+x 2*v 0))

noncomputable def cubicOutput (a c : ℝ) (x : Fin 3 → ℝ) : ℝ := c*x 0+a*x 2

noncomputable def cubicOrbit (a b c : ℝ) (x : Fin 3 → ℝ) : ℕ → (Fin 3 → ℝ)
  | 0 => x
  | k+1 => cubicStep a b c (cubicOrbit a b c x k)

noncomputable def cubicObservation (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c,0,a;-a*c,c-a*b,-a^2;a^2*c,a^2*b-a*c,a^3-a*b+c]

noncomputable def cubicObservationVector (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => cubicOutput a c (cubicOrbit a b c x k.val)

noncomputable def strictCubicEnergy (a b c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3,cubicEnergy a b c (cubicOrbit a b c x k.val)

noncomputable def strictCubicDerivative (a b c : ℝ) (x v : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3,cubicEnergyDerivative a b c (cubicOrbit a b c x k.val) (cubicOrbit a b c v k.val)

theorem cubic_step_matrix (a b c : ℝ) (x : Fin 3 → ℝ) :
    cubicStep a b c x=(cubicCompanion a b c).mulVec x := by
  funext i
  fin_cases i
  · simp [cubicStep,cubicCompanion,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
  · simp [cubicStep,cubicCompanion,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
  · simp [cubicStep,cubicCompanion,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
    ring

theorem cubic_energy_squares (a b c : ℝ) (ha : a ≠ 0) (x : Fin 3 → ℝ) :
    cubicEnergy a b c x=a*(x 2+(c/a)*x 0)^2+
      (c*(a*b-c)/a)*(x 0)^2+(a*b-c)*(x 1)^2 := by
  unfold cubicEnergy
  field_simp [ha]
  ring

theorem cubic_energy_nonneg (a b c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hdelta : 0 < a*b-c) (x : Fin 3 → ℝ) : 0 ≤ cubicEnergy a b c x := by
  rw [cubic_energy_squares a b c ha.ne']
  have hcoeff : 0 < c*(a*b-c)/a := div_pos (mul_pos hc hdelta) ha
  positivity

theorem cubic_energy_positive (a b c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hdelta : 0 < a*b-c) (x : Fin 3 → ℝ) (hx : x ≠ 0) : 0 < cubicEnergy a b c x := by
  have hcoeff : 0 < c*(a*b-c)/a := div_pos (mul_pos hc hdelta) ha
  by_cases h0 : x 0=0
  · by_cases h1 : x 1=0
    · have h2 : x 2 ≠ 0 := by
        intro hz
        apply hx
        funext i
        fin_cases i <;> simp [h0,h1,hz]
      simp only [cubicEnergy,h0,h1,zero_pow (by norm_num : (2:ℕ) ≠ 0),
        mul_zero,zero_mul,zero_add,add_zero]
      exact mul_pos ha (sq_pos_of_ne_zero h2)
    · rw [cubic_energy_squares a b c ha.ne']
      have hp := mul_pos hdelta (sq_pos_of_ne_zero h1)
      have hn := mul_nonneg ha.le (sq_nonneg (x 2+(c/a)*x 0))
      have hn' := mul_nonneg hcoeff.le (sq_nonneg (x 0))
      linarith
  · rw [cubic_energy_squares a b c ha.ne']
    have hp := mul_pos hcoeff (sq_pos_of_ne_zero h0)
    have hn := mul_nonneg ha.le (sq_nonneg (x 2+(c/a)*x 0))
    have hn' := mul_nonneg hdelta.le (sq_nonneg (x 1))
    linarith

theorem cubic_energy_dissipation (a b c : ℝ) (x : Fin 3 → ℝ) :
    cubicEnergyDerivative a b c x (cubicStep a b c x)=-2*(cubicOutput a c x)^2 := by
  simp [cubicEnergyDerivative,cubicStep,cubicOutput]
  ring

theorem cubic_observation_vector_matrix (a b c : ℝ) (x : Fin 3 → ℝ) :
    cubicObservationVector a b c x=(cubicObservation a b c).mulVec x := by
  funext k
  fin_cases k <;> simp [cubicObservationVector,cubicOutput,cubicOrbit,cubicStep,
    cubicObservation,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem cubic_observation_det (a b c : ℝ) : (cubicObservation a b c).det=c*(a*b-c)^2 := by
  simp [cubicObservation,Matrix.det_fin_three]
  ring

theorem cubic_orbit_step (a b c : ℝ) (x : Fin 3 → ℝ) (k : ℕ) :
    cubicOrbit a b c (cubicStep a b c x) k=cubicStep a b c (cubicOrbit a b c x k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cubicOrbit,ih]

theorem strict_cubic_positive (a b c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hdelta : 0 < a*b-c) (x : Fin 3 → ℝ) (hx : x ≠ 0) : 0 < strictCubicEnergy a b c x := by
  have hp := cubic_energy_positive a b c ha hc hdelta x hx
  have hle := Finset.single_le_sum
    (f := fun k : Fin 3 => cubicEnergy a b c (cubicOrbit a b c x k.val))
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) =>
      cubic_energy_nonneg a b c ha hc hdelta (cubicOrbit a b c x k.val)) (Finset.mem_univ (0:Fin 3))
  exact hp.trans_le (by simpa only [strictCubicEnergy,cubicOrbit] using hle)

theorem strict_cubic_dissipation (a b c : ℝ) (x : Fin 3 → ℝ) :
    strictCubicDerivative a b c x (cubicStep a b c x)=
      -2*(∑ k : Fin 3,(cubicObservationVector a b c x k)^2) := by
  unfold strictCubicDerivative
  simp_rw [cubic_orbit_step,cubic_energy_dissipation]
  simp only [cubicObservationVector,← Finset.mul_sum]

theorem strict_cubic_negative (a b c : ℝ) (hc : 0 < c) (hdelta : 0 < a*b-c)
    (x : Fin 3 → ℝ) (hx : x ≠ 0) : strictCubicDerivative a b c x (cubicStep a b c x) < 0 := by
  have hdet : (cubicObservation a b c).det ≠ 0 := by
    rw [cubic_observation_det]
    exact (mul_pos hc (sq_pos_of_pos hdelta)).ne'
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hobs : cubicObservationVector a b c x ≠ 0 := by
    rw [cubic_observation_vector_matrix]
    intro hzero
    apply hx
    apply hinj
    simpa using hzero
  obtain ⟨k,hk⟩ : ∃ k,cubicObservationVector a b c x k ≠ 0 := by
    by_contra! hz
    exact hobs (funext hz)
  have hle := Finset.single_le_sum
    (f := fun j : Fin 3 => (cubicObservationVector a b c x j)^2)
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
    sq_nonneg (cubicObservationVector a b c x j)) (Finset.mem_univ k)
  have hp := (sq_pos_of_ne_zero hk).trans_le hle
  rw [strict_cubic_dissipation]
  linarith

end SharedResourceDynamics
