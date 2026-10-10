module
public import proofs.SharedResourceRealizations.Source
public import proofs.SharedResourceRealizations.HomogeneousHurwitz
public import proofs.SharedResourceDynamics.QuarticHurwitz

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

/-! Exact stationary states and root certificates for the one-module example.
The nonlinear conclusions are composed in CounterexampleDynamics. -/

noncomputable def exampleRates : Rates (Fin 1) :=
  ⟨fun _ => 2, fun _ => 4, fun _ => 1, 4, 2/9, 1/10⟩

noncomputable def exampleState (z : ℝ) : State (Fin 1) :=
  ⟨fun _ => 2, fun _ => 10/(z+2), z, (4*z+(2/9)*z^2)/(21/10)⟩

theorem example_rates_positive : exampleRates.Positive := by
  norm_num [Rates.Positive, exampleRates]

theorem example_state_positive (z : ℝ) (hz : 0 < z) :
    (exampleState z).Positive := by
  dsimp [State.Positive, exampleState]
  refine ⟨fun _ => ⟨by norm_num, div_pos (by norm_num) (by linarith)⟩,hz,?_⟩
  positivity

theorem example_stationary_iff (z : ℝ) (hz : 0 < z) :
    Stationary exampleRates (exampleState z) ↔
      z=3/2 ∨ z=3 ∨ z=7 := by
  have hden : z+2 ≠ 0 := by linarith
  have hA : ∀ i, fA exampleRates (exampleState z) i=0 := by
    intro i
    dsimp [fA, exampleRates, exampleState]
    field_simp
    ring
  have hB : ∀ i, fB exampleRates (exampleState z) i=0 := by
    intro i
    dsimp [fB, exampleRates, exampleState]
    field_simp
    ring
  have hH : fH exampleRates (exampleState z)=0 := by
    dsimp [fH, exampleRates, exampleState]
    ring
  have hZ : fZ exampleRates (exampleState z)=
      -4*(2*z-3)*(z-3)*(z-7)/(63*(z+2)) := by
    simp [fZ, exampleRates, exampleState]
    field_simp
    ring
  have hstat : Stationary exampleRates (exampleState z) ↔
      fZ exampleRates (exampleState z)=0 :=
    ⟨fun h => h.2.1, fun h => ⟨fun i => ⟨hA i,hB i⟩,h,hH⟩⟩
  rw [hstat,hZ,div_eq_zero_iff]
  have h63 : 63*(z+2) ≠ 0 := mul_ne_zero (by norm_num) hden
  simp only [h63, or_false, mul_eq_zero]
  constructor
  · intro h
    rcases h with ((hc | hlow) | hmid) | hhigh
    · norm_num at hc
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · intro h
    rcases h with h | h | h
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)

/-- Exhaustiveness refers to the original four stationary equations, not
merely to the cubic after a supplied reconstruction. -/
theorem example_all_positive_equilibria (x : State (Fin 1))
    (hx : x.Positive) (hs : Stationary exampleRates x) :
    x=exampleState (3/2) ∨ x=exampleState 3 ∨ x=exampleState 7 := by
  have hA := (hs.1 0).1
  have hB := (hs.1 0).2
  have hH := hs.2.2
  dsimp [fA,fB,fH,exampleRates] at hA hB hH
  have hquad : (x.A 0-2)*(x.A 0+3)=0 := by
    linear_combination -(hA+hB)
  have hAx : x.A 0=2 := by
    rcases mul_eq_zero.mp hquad with h | h
    · linarith
    · linarith [(hx.1 0).1]
  have hden : x.z+2 ≠ 0 := by linarith [hx.2.1]
  have hBx : x.B 0=10/(x.z+2) := by
    apply (eq_div_iff hden).mpr
    linear_combination -hA-2*hB
  have hHx : x.H=(4*x.z+(2/9)*x.z^2)/(21/10) := by
    apply (eq_div_iff (by norm_num : (21/10:ℝ) ≠ 0)).mpr
    linear_combination -hH
  have hrec : x=exampleState x.z := by
    cases x with
    | mk A B z H =>
      have ha : A=fun _ => (2:ℝ) := by
        funext i
        fin_cases i
        exact hAx
      have hb : B=fun _ => (10/(z+2):ℝ) := by
        funext i
        fin_cases i
        exact hBx
      change H=(4*z+(2/9)*z^2)/(21/10) at hHx
      simp only [exampleState, ha,hb,hHx]
  have hr : x.z=3/2 ∨ x.z=3 ∨ x.z=7 :=
    (example_stationary_iff x.z hx.2.1).mp (hrec ▸ hs)
  rcases hr with h | h | h
  · exact Or.inl (by rw [hrec,h])
  · exact Or.inr (Or.inl (by rw [hrec,h]))
  · exact Or.inr (Or.inr (by rw [hrec,h]))

theorem example_three_distinct_positive_equilibria :
    (exampleState (3/2)).Positive ∧ Stationary exampleRates (exampleState (3/2)) ∧
    (exampleState 3).Positive ∧ Stationary exampleRates (exampleState 3) ∧
    (exampleState 7).Positive ∧ Stationary exampleRates (exampleState 7) ∧
    exampleState (3/2) ≠ exampleState 3 ∧
    exampleState (3/2) ≠ exampleState 7 ∧ exampleState 3 ≠ exampleState 7 := by
  refine ⟨example_state_positive _ (by norm_num),
    (example_stationary_iff _ (by norm_num)).mpr (Or.inl rfl),
    example_state_positive _ (by norm_num),
    (example_stationary_iff _ (by norm_num)).mpr (Or.inr (Or.inl rfl)),
    example_state_positive _ (by norm_num),
    (example_stationary_iff _ (by norm_num)).mpr (Or.inr (Or.inr rfl)),?_,?_,?_⟩ <;>
    intro h <;> have hz := congrArg State.z h <;> norm_num [exampleState] at hz

/-- Exact Hurwitz inequalities at the lower equilibrium; d>=1 is not used. -/
theorem example_lower_root_certificate (root : ℂ)
    (h : root^4+(2498/105:ℂ)*root^3+(21347/140:ℂ)*root^2+
      (78479/420:ℂ)*root+11=0) : root.re < 0 := by
  apply quartic_roots_negative_real (2498/105) (21347/140) (78479/420) 11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) root
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using h

theorem example_upper_root_certificate (root : ℂ)
    (h : root^4+(973/30:ℂ)*root^3+(26443/90:ℂ)*root^2+
      (53443/90:ℂ)*root+88/3=0) : root.re < 0 := by
  apply quartic_roots_negative_real (973/30) (26443/90) (53443/90) (88/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) root
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using h

noncomputable def exampleMiddleCharacteristic (r : ℝ) : ℝ :=
  r^4+(773/30)*r^3+(1807/10)*r^2+(7661/30)*r-8

/-- A positive real characteristic root lies in (0,1). The actual Jacobian
and nonlinear exit argument are developed in the middle-state modules. -/
theorem example_middle_positive_root :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ exampleMiddleCharacteristic r=0 := by
  have hc : ContinuousOn exampleMiddleCharacteristic (Set.Icc 0 1) := by
    unfold exampleMiddleCharacteristic
    fun_prop
  have h0 : exampleMiddleCharacteristic 0 < 0 := by
    norm_num [exampleMiddleCharacteristic]
  have h1 : 0 < exampleMiddleCharacteristic 1 := by
    norm_num [exampleMiddleCharacteristic]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Set.Icc (exampleMiddleCharacteristic 0)
      (exampleMiddleCharacteristic 1) from ⟨h0.le,h1.le⟩)
  refine ⟨r,?_,?_,he⟩
  · by_contra h
    have hz : r=0 := by linarith [hr.1]
    subst r
    linarith
  · by_contra h
    have hz : r=1 := by linarith [hr.2]
    subst r
    linarith

end SharedResourceDynamics
