module
public import proofs.SharedResourceDynamics.CertifiedBlockEnergy
public import proofs.SharedResourceDynamics.HomogeneousStability
public import proofs.SharedResourceDynamics.ExactCounterexample

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission

/-- Internal analytic bridge. The endpoint supplies the constructed energy
of the actual Jacobian; positive global solutions follow from permanence. -/
theorem nonlinear_stability_of_actual_energy {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (xstar : State I) (hs : Stationary p xstar)
    (Henergy : StrictBilinearEnergy (Species I → ℝ) (jacobianCLM p (coordinates xstar))) :
    LocallyExponentiallyStable p xstar := by
  obtain ⟨rho,C,alpha,hrho,hC,halpha,hestimate⟩ := nonlinear_exponential_estimate
    (jacobianCLM p (coordinates xstar)) Henergy (remainderVector p) (remainderConstant p)
    (remainderConstant_positive p).le (norm_remainderVector p)
  refine ⟨rho,C,alpha,hrho,hC,halpha,?_⟩
  intro x0 hx0 hnear
  obtain ⟨X,hX⟩ := exists_unique_positive_forward p hp x0 hx0
  have hshift := shifted_trajectory_equation p xstar hs X hX.2.1
  have hinit : ‖coordinates (X 0)-coordinates xstar‖ < rho := by
    rw [hX.1]
    exact hnear
  refine ⟨X,hX,?_⟩
  intro t ht
  have hdecay := hestimate (fun s => coordinates (X s)-coordinates xstar)
    hshift.1 hshift.2 hinit t ht
  simpa only [hX.1] using hdecay

theorem example_lower_average_energy :
    ∀ x : Fin 4 → ℝ,x ≠ 0 →
      0 < averageEnergy 4 (3/2) 1 (20/7) 4 (1/3) (1/10) x ∧
      averageEnergyDerivative 4 (3/2) 1 (20/7) 4 (1/3) (1/10) x
        ((averageBlock 4 (3/2) 1 (20/7) 4 (1/3) (1/10)).mulVec x) < 0 := by
  intro x hx
  exact certified_average_energy _ _ _ _ _ _ _
    (by norm_num [hurwitzC1]) (by norm_num [hurwitzC3]) (by norm_num [hurwitzC4])
    (by norm_num [hurwitzC1,hurwitzC2,hurwitzC3,hurwitzC4]) x hx

theorem example_upper_average_energy :
    ∀ x : Fin 4 → ℝ,x ≠ 0 →
      0 < averageEnergy 4 7 1 (10/9) 4 (14/9) (1/10) x ∧
      averageEnergyDerivative 4 7 1 (10/9) 4 (14/9) (1/10) x
        ((averageBlock 4 7 1 (10/9) 4 (14/9) (1/10)).mulVec x) < 0 := by
  intro x hx
  exact certified_average_energy _ _ _ _ _ _ _
    (by norm_num [hurwitzC1]) (by norm_num [hurwitzC3]) (by norm_num [hurwitzC4])
    (by norm_num [hurwitzC1,hurwitzC2,hurwitzC3,hurwitzC4]) x hx

/-- A nonlinear conclusion at d=1/10, derived from the exact original
stationary equations and strict coefficient inequalities. -/
theorem example_lower_nonlinear_stability :
    LocallyExponentiallyStable exampleRates (exampleState (3/2)) := by
  apply nonlinear_stability_of_actual_energy exampleRates example_rates_positive
    (exampleState (3/2))
    ((example_stationary_iff _ (by norm_num)).mpr (Or.inl rfl))
  have havg : ∀ x : Fin 4 → ℝ,x ≠ 0 →
      0 < averageEnergy (2*1*2) (3/2) 1 ((Fintype.card (Fin 1):ℝ)*(20/7))
        4 ((2/9)*(3/2)) (1/10) x ∧
      averageEnergyDerivative (2*1*2) (3/2) 1 ((Fintype.card (Fin 1):ℝ)*(20/7))
        4 ((2/9)*(3/2)) (1/10) x
        ((averageBlock (2*1*2) (3/2) 1 ((Fintype.card (Fin 1):ℝ)*(20/7))
          4 ((2/9)*(3/2)) (1/10)).mulVec x) < 0 := by
    norm_num only [Fintype.card_fin,Nat.cast_one,one_mul] at ⊢
    convert example_lower_average_energy using 1
  have H := certifiedPhysicalEnergy (I:=Fin 1) 2 4 1 4 (2/9) (1/10)
    2 (20/7) (3/2) (65/21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) havg
  have hstate : exampleState (3/2)=homogeneousState (Fin 1) 2 (20/7) (3/2) (65/21) := by
    norm_num [exampleState,homogeneousState]
  simpa only [exampleRates,homogeneousRates,hstate] using H

theorem example_upper_nonlinear_stability :
    LocallyExponentiallyStable exampleRates (exampleState 7) := by
  apply nonlinear_stability_of_actual_energy exampleRates example_rates_positive
    (exampleState 7)
    ((example_stationary_iff _ (by norm_num)).mpr (Or.inr (Or.inr rfl)))
  have havg : ∀ x : Fin 4 → ℝ,x ≠ 0 →
      0 < averageEnergy (2*1*2) 7 1 ((Fintype.card (Fin 1):ℝ)*(10/9))
        4 ((2/9)*7) (1/10) x ∧
      averageEnergyDerivative (2*1*2) 7 1 ((Fintype.card (Fin 1):ℝ)*(10/9))
        4 ((2/9)*7) (1/10) x
        ((averageBlock (2*1*2) 7 1 ((Fintype.card (Fin 1):ℝ)*(10/9))
          4 ((2/9)*7) (1/10)).mulVec x) < 0 := by
    norm_num only [Fintype.card_fin,Nat.cast_one,one_mul] at ⊢
    convert example_upper_average_energy using 1
  have H := certifiedPhysicalEnergy (I:=Fin 1) 2 4 1 4 (2/9) (1/10)
    2 (10/9) 7 (500/27) (by norm_num) (by norm_num) (by norm_num) (by norm_num) havg
  have hstate : exampleState 7=homogeneousState (Fin 1) 2 (10/9) 7 (500/27) := by
    norm_num [exampleState,homogeneousState]
  simpa only [exampleRates,homogeneousRates,hstate] using H

/-- The positive stationary set has exactly three members, and both outer
members are locally exponentially stable. CounterexampleDynamics combines
this result with the nonlinear exit theorem for the middle equilibrium. -/
theorem example_equilibria_and_outer_stability : exampleRates.Positive ∧
    (∀ x : State (Fin 1),x.Positive →
      (Stationary exampleRates x ↔
        x=exampleState (3/2) ∨ x=exampleState 3 ∨ x=exampleState 7)) ∧
    (exampleState (3/2)).Positive ∧ (exampleState 3).Positive ∧ (exampleState 7).Positive ∧
    LocallyExponentiallyStable exampleRates (exampleState (3/2)) ∧
    LocallyExponentiallyStable exampleRates (exampleState 7) := by
  refine ⟨example_rates_positive,?_,example_state_positive _ (by norm_num),
    example_state_positive _ (by norm_num),example_state_positive _ (by norm_num),
    example_lower_nonlinear_stability,example_upper_nonlinear_stability⟩
  intro x hx
  constructor
  · exact example_all_positive_equilibria x hx
  · intro h
    rcases h with rfl | rfl | rfl
    · exact (example_stationary_iff _ (by norm_num)).mpr (Or.inl rfl)
    · exact (example_stationary_iff _ (by norm_num)).mpr (Or.inr (Or.inl rfl))
    · exact (example_stationary_iff _ (by norm_num)).mpr (Or.inr (Or.inr rfl))

end SharedResourceDynamics
