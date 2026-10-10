module
public import proofs.SharedResourceDynamics.PhysicalBlockEnergy
public import proofs.SharedResourceDynamics.ExponentialEstimate
public import proofs.SharedResourceDynamics.ClassicalPermanence

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations SharedResourceSubmission Set

theorem stationary_source_zero {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (hs : Stationary p x) : sourceDerivative p x=0 := by
  rw [literal_source_adapter]
  funext s
  rcases s with ⟨i,k⟩ | k <;> fin_cases k
  · exact (hs.1 i).1
  · exact (hs.1 i).2
  · exact hs.2.1
  · exact hs.2.2

theorem coordinate_field_state {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) : coordinateField p (coordinates x)=sourceDerivative p x := by
  rw [coordinateField,from_coordinates_state]

/-- Positive parameters give an actual global classical solution, unique
among positive forward solutions, for every positive initial state. -/
theorem exists_unique_positive_forward {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (x0 : State I) (hx0 : x0.Positive) :
    ∃ X,UniqueForwardFrom p x0 X := by
  obtain ⟨K,hne,hcomp,hpos,habs⟩ := uniform_permanence p hp
  have hQ : IsCompact (coordinates '' ({x0} : Set (State I))) := by
    simpa only [image_singleton] using (isCompact_singleton : IsCompact {coordinates x0})
  have hQpos : ∀ x ∈ ({x0} : Set (State I)),x.Positive := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact hx0
  obtain ⟨T,hT,hprop⟩ := habs {x0} hQ hQpos
  obtain ⟨X,hX,htrap⟩ := hprop x0 (mem_singleton x0)
  exact ⟨X,hX⟩

/-- The shifted trajectory solves exactly J h + R(h), with the Jacobian
and quadratic remainder derived from the original polynomial equations. -/
theorem shifted_trajectory_equation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (xstar : State I) (hs : Stationary p xstar)
    (X : ℝ → State I) (hX : ForwardSolution p X) :
    ContinuousOn (fun t => coordinates (X t)-coordinates xstar) (Ici 0) ∧
      ∀ t,0 ≤ t → HasDerivWithinAt (fun s => coordinates (X s)-coordinates xstar)
        (jacobianCLM p (coordinates xstar) (coordinates (X t)-coordinates xstar)+
          remainderVector p (coordinates (X t)-coordinates xstar)) (Ici 0) t := by
  have hF : coordinateField p (coordinates xstar)=0 := by
    rw [coordinate_field_state,stationary_source_zero p xstar hs]
  refine ⟨hX.1.sub continuous_const.continuousOn,?_⟩
  intro t ht
  have hfield : sourceDerivative p (X t)=
      jacobianCLM p (coordinates xstar) (coordinates (X t)-coordinates xstar)+
        remainderVector p (coordinates (X t)-coordinates xstar) := by
    calc
      sourceDerivative p (X t)=coordinateField p (coordinates (X t)) :=
        (coordinate_field_state p (X t)).symm
      _ = coordinateField p (coordinates xstar+(coordinates (X t)-coordinates xstar)) := by
        congr 1
        abel
      _ = _ := by rw [field_vector_taylor,hF,zero_add]
  rw [← hfield]
  exact (hX.2.1 t ht).sub_const (coordinates xstar)

end SharedResourceDynamics

namespace SharedResourceSubmission
open SharedResourceRealizations SharedResourceDynamics

/-- Quantitative local exponential stability of the original nonlinear
homogeneous ODE at every positive equilibrium for d>=1. The proof constructs
the actual Jacobian energy and concludes global positive unique solutions. -/
theorem homogeneous_nonlinear_stability {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (a b e u v d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hu : 0 < u)
    (hv : 0 < v) (hd : 1 ≤ d) (xstar : State I)
    (hx : xstar.Positive) (hs : Stationary (homogeneousRates I a b e u v d) xstar) :
    LocallyExponentiallyStable (homogeneousRates I a b e u v d) xstar := by
  let p := homogeneousRates I a b e u v d
  have hp : p.Positive := ⟨fun _ => ⟨ha,hb,he⟩,hu,hv,by
    change 0 < d
    linarith⟩
  obtain ⟨A,B,hA,hB,hshape⟩ := homogeneous_stationary_shape a b e u v d hp xstar hx hs
  let J := jacobianCLM p (coordinates xstar)
  have Henergy : StrictBilinearEnergy (Species I → ℝ) J := by
    have H := homogeneousPhysicalEnergy (I := I) a b e u v d A B xstar.z xstar.H
      he hu hv hd hA hB hx.2.1
    simpa only [← hshape] using H
  obtain ⟨rho,C,alpha,hrho,hC,halpha,hestimate⟩ := nonlinear_exponential_estimate
    J Henergy (remainderVector p) (remainderConstant p) (remainderConstant_positive p).le
    (norm_remainderVector p)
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

end SharedResourceSubmission
