module
public import proofs.SharedResourceDynamics.ChetaevEstimate
public import proofs.SharedResourceDynamics.PositivePerturbations
public import proofs.SharedResourceDynamics.EquilibriumStability

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission

/-- Internal Chetaev composition for the actual ODE. An example endpoint
must construct B and its positive direction from its computed Jacobian.
Global positive solutions and the ordinary nonlinear exit are conclusions. -/
theorem nonlinear_instability_of_actual_form {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (xstar : State I) (hx : xstar.Positive) (hs : Stationary p xstar)
    (B : (Species I → ℝ) →L[ℝ] (Species I → ℝ) →L[ℝ] ℝ)
    (hsym : ∀ x y,B x y=B y x)
    (hpositive : ∀ h,h ≠ 0 → 0 < B h (jacobianCLM p (coordinates xstar) h))
    (v : Species I → ℝ) (hv : 0 < symmetricFormEnergy B v) : Unstable p xstar := by
  obtain ⟨rho,hrho,hexit⟩ := chetaev_nonlinear_exit (jacobianCLM p (coordinates xstar))
    B hsym hpositive (remainderVector p) (remainderConstant p) (remainderConstant_positive p).le
      (norm_remainderVector p)
  obtain ⟨eta,heta,hline⟩ := positive_line_neighborhood (coordinates xstar) v (coordinates_positive xstar hx)
  refine ⟨rho,hrho,?_⟩
  intro delta hdelta
  let theta := min (eta/2) (delta/(2*(‖v‖+1)))
  have hden : 0 < 2*(‖v‖+1) := by positivity
  have htheta : 0 < theta := lt_min (by positivity) (div_pos hdelta hden)
  have hthetaeta : |theta| < eta := by
    rw [abs_of_pos htheta]
    have h := min_le_left (eta/2) (delta/(2*(‖v‖+1)))
    dsimp [theta]
    linarith
  have hnorm : theta*‖v‖ < delta := by
    have h := min_le_right (eta/2) (delta/(2*(‖v‖+1)))
    have hm : theta*(2*(‖v‖+1)) ≤ delta := (le_div_iff₀ hden).mp h
    nlinarith [norm_nonneg v]
  let x0 := fromCoordinates (coordinates xstar+theta • v)
  have hx0 : x0.Positive := by
    apply (coordinates_positive_iff x0).mp
    rw [show coordinates x0=coordinates xstar+theta • v from coordinates_fromCoordinates _]
    exact hline theta hthetaeta
  have hcoord : coordinates x0-coordinates xstar=theta • v := by
    rw [show coordinates x0=coordinates xstar+theta • v from coordinates_fromCoordinates _]
    abel
  have hnear : ‖coordinates x0-coordinates xstar‖ < delta := by
    rw [hcoord,norm_smul,Real.norm_eq_abs,abs_of_pos htheta]
    exact hnorm
  obtain ⟨X,hX⟩ := exists_unique_positive_forward p hp x0 hx0
  have hshift := shifted_trajectory_equation p xstar hs X hX.2.1
  have hE0 : 0 < symmetricFormEnergy B (coordinates (X 0)-coordinates xstar) := by
    rw [hX.1,hcoord,symmetric_form_energy_smul]
    exact mul_pos (sq_pos_of_pos htheta) hv
  obtain ⟨t,ht,hout⟩ := hexit (fun s => coordinates (X s)-coordinates xstar)
    hshift.1 hshift.2 hE0
  exact ⟨x0,hx0,hnear,X,hX,t,ht,hout⟩

end SharedResourceDynamics
