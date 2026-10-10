module
public import proofs.SharedResourceDynamics.TransportedBalancedEnergy
public import proofs.SharedResourceDynamics.ExponentialEstimate

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission Set

theorem exists_unique_transported_forward {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (sa sb : I → I → ℝ)
    (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j)
    (hda : ∀ i,sa i i=0) (hdb : ∀ i,sb i i=0)
    (x0 : State I) (hx0 : x0.Positive) :
    ∃ X,TransportedUniqueForwardFrom p sa sb x0 X := by
  obtain ⟨K,hne,hcomp,hpos,habs⟩ := transported_uniform_permanence p hp sa sb hsa hsb hda hdb
  have hQ : IsCompact (coordinates '' ({x0} : Set (State I))) := by
    simpa only [image_singleton] using (isCompact_singleton : IsCompact {coordinates x0})
  obtain ⟨T,hT,hprop⟩ := habs {x0} hQ (by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact hx0)
  obtain ⟨X,hX,htrap⟩ := hprop x0 (mem_singleton x0)
  exact ⟨X,hX⟩

theorem transported_shifted_trajectory_equation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (xstar : State I)
    (hzero : abSourceDerivative p sa sb xstar=0) (X : ℝ → State I)
    (hX : TransportedForwardSolution p sa sb X) :
    ContinuousOn (fun t => coordinates (X t)-coordinates xstar) (Ici 0) ∧
      ∀ t,0 ≤ t → HasDerivWithinAt (fun s => coordinates (X s)-coordinates xstar)
        (transportedJacobianCLM p sa sb (coordinates xstar) (coordinates (X t)-coordinates xstar)+
          remainderVector p (coordinates (X t)-coordinates xstar)) (Ici 0) t := by
  have hstate (x : State I) : fromCoordinates (coordinates x)=x := by cases x; rfl
  have hF : transportedCoordinateField p sa sb (coordinates xstar)=0 := by
    rw [transportedCoordinateField,hstate,hzero]
  refine ⟨hX.1.sub continuous_const.continuousOn,?_⟩
  intro t ht
  have hfield : abSourceDerivative p sa sb (X t)=
      transportedJacobianCLM p sa sb (coordinates xstar) (coordinates (X t)-coordinates xstar)+
        remainderVector p (coordinates (X t)-coordinates xstar) := by
    calc
      _ = transportedCoordinateField p sa sb (coordinates (X t)) := by
        rw [transportedCoordinateField,hstate]
      _ = transportedCoordinateField p sa sb
          (coordinates xstar+(coordinates (X t)-coordinates xstar)) := by
        congr 1
        abel
      _ = _ := by rw [transported_vector_taylor,hF,zero_add]
  rw [← hfield]
  exact (hX.2.1 t ht).sub_const (coordinates xstar)

end SharedResourceDynamics

namespace SharedResourceSubmission
open SharedResourceRealizations SharedResourceDynamics

/-- Local exponential stability of the actual transported nonlinear ODE.
The ordinary complex-balanced realization supplies the strict weighted
energy; global positive existence and uniqueness are conclusions. -/
theorem transported_complex_balanced_nonlinear_stability {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (sa sb : I → I → ℝ) (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j)
    (hda : ∀ i,sa i i=0) (hdb : ∀ i,sb i i=0)
    (xstar : State I) (hx : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb)) :
    TransportedLocallyExponentiallyStable p sa sb xstar := by
  obtain ⟨Henergy⟩ := exists_transported_complex_balanced_energy p hp sa sb xstar hx hcb
  let J := transportedJacobianCLM p sa sb (coordinates xstar)
  obtain ⟨rho,C,alpha,hrho,hC,halpha,hestimate⟩ := nonlinear_exponential_estimate
    J Henergy (remainderVector p) (remainderConstant p) (remainderConstant_positive p).le
    (norm_remainderVector p)
  refine ⟨rho,C,alpha,hrho,hC,halpha,?_⟩
  intro x0 hx0 hnear
  obtain ⟨X,hX⟩ := exists_unique_transported_forward p hp sa sb hsa hsb hda hdb x0 hx0
  have hzero := transported_complex_balanced_field_zero p sa sb xstar hx hcb
  have hshift := transported_shifted_trajectory_equation p sa sb xstar hzero X hX.2.1
  have hinit : ‖coordinates (X 0)-coordinates xstar‖ < rho := by
    rw [hX.1]
    exact hnear
  refine ⟨X,hX,?_⟩
  intro t ht
  have hdecay := hestimate (fun s => coordinates (X s)-coordinates xstar)
    hshift.1 hshift.2 hinit t ht
  simpa only [hX.1] using hdecay

end SharedResourceSubmission
