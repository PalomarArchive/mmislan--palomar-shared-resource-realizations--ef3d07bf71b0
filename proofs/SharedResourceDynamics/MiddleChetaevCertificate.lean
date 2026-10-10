module
public import proofs.SharedResourceDynamics.NonlinearInstability

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission

/-! One exact integer form for the actual middle equilibrium. The
coefficient matrix is symmetric and satisfies Jᵀ B+B J=2D I, with
D=487769384688. The certificate is proved from the actual Jacobian and
the displayed integer coefficients. -/

noncomputable def middleChetaevForm
    (x y : Species (Fin 1) → ℝ) : ℝ :=
  694005875236*x (.inl (0,0))*y (.inl (0,0))+
  4750798870089*x (.inl (0,1))*y (.inl (0,1))+
  4868127202745*x (.inr 0)*y (.inr 0)+
  9619986493220*x (.inr 1)*y (.inr 1)+
  1884029157738*(x (.inl (0,0))*y (.inl (0,1))+x (.inl (0,1))*y (.inl (0,0)))-
  1992317651642*(x (.inl (0,0))*y (.inr 0)+x (.inr 0)*y (.inl (0,0)))-
  2807871292060*(x (.inl (0,0))*y (.inr 1)+x (.inr 1)*y (.inl (0,0)))-
  4940539315481*(x (.inl (0,1))*y (.inr 0)+x (.inr 0)*y (.inl (0,1)))-
  6978974003830*(x (.inl (0,1))*y (.inr 1)+x (.inr 1)*y (.inl (0,1)))+
  6896580340150*(x (.inr 0)*y (.inr 1)+x (.inr 1)*y (.inr 0))

theorem middle_form_symmetric (x y : Species (Fin 1) → ℝ) :
    middleChetaevForm x y=middleChetaevForm y x := by
  unfold middleChetaevForm
  ring

theorem middle_form_add (x y v : Species (Fin 1) → ℝ) :
    middleChetaevForm (x+y) v=middleChetaevForm x v+middleChetaevForm y v := by
  simp only [middleChetaevForm,Pi.add_apply]
  ring

theorem middle_form_smul (r : ℝ) (x v : Species (Fin 1) → ℝ) :
    middleChetaevForm (r • x) v=r*middleChetaevForm x v := by
  simp only [middleChetaevForm,Pi.smul_apply,smul_eq_mul]
  ring

noncomputable def middleChetaevCLM :
    (Species (Fin 1) → ℝ) →L[ℝ] (Species (Fin 1) → ℝ) →L[ℝ] ℝ :=
  finiteBilinearCLM (curriedBilinear middleChetaevForm
    middle_form_symmetric middle_form_add middle_form_smul)

@[simp] theorem middle_form_apply (x y : Species (Fin 1) → ℝ) :
    middleChetaevCLM x y=middleChetaevForm x y := rfl

theorem middle_actual_jacobian_components (h : Species (Fin 1) → ℝ) :
    jacobianCLM exampleRates (coordinates (exampleState 3)) h (.inl (0,0))=
      -10*h (.inl (0,0))+5*h (.inl (0,1))+2*h (.inr 0) ∧
    jacobianCLM exampleRates (coordinates (exampleState 3)) h (.inl (0,1))=
      5*h (.inl (0,0))-5*h (.inl (0,1))-2*h (.inr 0) ∧
    jacobianCLM exampleRates (coordinates (exampleState 3)) h (.inr 0)=
      h (.inl (0,0))-3*h (.inl (0,1))-(26/3)*h (.inr 0)+3*h (.inr 1) ∧
    jacobianCLM exampleRates (coordinates (exampleState 3)) h (.inr 1)=
      (16/3)*h (.inr 0)-(21/10)*h (.inr 1) := by
  constructor
  · norm_num [jacobianCLM,jacobianLinearMap,coordinates,fromCoordinates,
      jacobianAction,exampleRates,exampleState,Fin.sum_univ_succ]
  constructor
  · norm_num [jacobianCLM,jacobianLinearMap,coordinates,fromCoordinates,
      jacobianAction,exampleRates,exampleState,Fin.sum_univ_succ]
  constructor <;>
    norm_num [jacobianCLM,jacobianLinearMap,coordinates,fromCoordinates,
      jacobianAction,exampleRates,exampleState,Fin.sum_univ_succ]
  ring

theorem middle_form_jacobian_identity (h : Species (Fin 1) → ℝ) :
    middleChetaevCLM h (jacobianCLM exampleRates (coordinates (exampleState 3)) h)=
      487769384688*((h (.inl (0,0)))^2+(h (.inl (0,1)))^2+
        (h (.inr 0))^2+(h (.inr 1))^2) := by
  obtain ⟨hA,hB,hZ,hH⟩ := middle_actual_jacobian_components h
  rw [middle_form_apply]
  dsimp only [middleChetaevForm]
  rw [hA,hB,hZ,hH]
  ring

theorem middle_form_strict_growth (h : Species (Fin 1) → ℝ) (hh : h ≠ 0) :
    0 < middleChetaevCLM h (jacobianCLM exampleRates (coordinates (exampleState 3)) h) := by
  have hsum : 0 < (h (.inl (0,0)))^2+(h (.inl (0,1)))^2+
      (h (.inr 0))^2+(h (.inr 1))^2 := by
    by_cases hA : h (.inl (0,0))=0
    · by_cases hB : h (.inl (0,1))=0
      · by_cases hZ : h (.inr 0)=0
        · have hH : h (.inr 1) ≠ 0 := by
            intro hH
            apply hh
            funext s
            rcases s with ⟨i,k⟩ | k
            · fin_cases i
              fin_cases k
              · simpa using hA
              · simpa using hB
            · fin_cases k <;> simp [hZ,hH]
          nlinarith [sq_pos_of_ne_zero hH,sq_nonneg (h (.inl (0,0))),
            sq_nonneg (h (.inl (0,1))),sq_nonneg (h (.inr 0))]
        · nlinarith [sq_pos_of_ne_zero hZ,sq_nonneg (h (.inl (0,0))),
            sq_nonneg (h (.inl (0,1))),sq_nonneg (h (.inr 1))]
      · nlinarith [sq_pos_of_ne_zero hB,sq_nonneg (h (.inl (0,0))),
          sq_nonneg (h (.inr 0)),sq_nonneg (h (.inr 1))]
    · nlinarith [sq_pos_of_ne_zero hA,sq_nonneg (h (.inl (0,1))),
        sq_nonneg (h (.inr 0)),sq_nonneg (h (.inr 1))]
  rw [middle_form_jacobian_identity]
  exact mul_pos (by norm_num) hsum

noncomputable def middlePositiveDirection : Species (Fin 1) → ℝ :=
  fun s => if s=(.inl (0,0) : Species (Fin 1)) then 1 else 0

theorem middle_direction_positive :
    0 < symmetricFormEnergy middleChetaevCLM middlePositiveDirection := by
  norm_num [symmetricFormEnergy,middle_form_apply,middleChetaevForm,middlePositiveDirection]

theorem example_middle_nonlinear_instability : Unstable exampleRates (exampleState 3) := by
  exact nonlinear_instability_of_actual_form exampleRates example_rates_positive
    (exampleState 3) (example_state_positive _ (by norm_num))
    ((example_stationary_iff _ (by norm_num)).mpr (Or.inr (Or.inl rfl)))
    middleChetaevCLM (fun x y => middle_form_symmetric x y)
    middle_form_strict_growth middlePositiveDirection middle_direction_positive

end SharedResourceDynamics
