module
public import proofs.SharedResourceRealizations.PublicationMain

@[expose] public section

namespace SharedResourceSubmission
open SharedResourceRealizations
open scoped Topology

/-! Ordinary trajectory and stability definitions, identical to those in
the independent full-scope statement draft. No proof certificate enters
any trajectory predicate. -/

def ForwardSolution {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (X : ℝ → State I) : Prop :=
  ContinuousOn (fun t => coordinates (X t)) (Set.Ici 0) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => coordinates (X s))
    (sourceDerivative p (X t)) (Set.Ici 0) t) ∧
  ∀ t, 0 ≤ t → (X t).Positive

def UniqueForwardFrom {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x0 : State I) (X : ℝ → State I) : Prop :=
  X 0=x0 ∧ ForwardSolution p X ∧
  ∀ Y, Y 0=x0 → ForwardSolution p Y → ∀ t, 0 ≤ t → Y t=X t

def LocallyExponentiallyStable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (xstar : State I) : Prop :=
  ∃ rho C alpha : ℝ, 0 < rho ∧ 0 < C ∧ 0 < alpha ∧
  ∀ x0 : State I, x0.Positive → ‖coordinates x0-coordinates xstar‖ < rho →
    ∃ X, UniqueForwardFrom p x0 X ∧ ∀ t, 0 ≤ t →
      ‖coordinates (X t)-coordinates xstar‖ ≤
        C*Real.exp (-alpha*t)*‖coordinates x0-coordinates xstar‖

def Unstable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (xstar : State I) : Prop :=
  ∃ eps : ℝ, 0 < eps ∧ ∀ delta : ℝ, 0 < delta →
    ∃ x0 : State I, x0.Positive ∧ ‖coordinates x0-coordinates xstar‖ < delta ∧
      ∃ X, UniqueForwardFrom p x0 X ∧ ∃ t : ℝ, 0 ≤ t ∧
        eps ≤ ‖coordinates (X t)-coordinates xstar‖

noncomputable def homogeneousRates (I : Type*) (a b e u v d : ℝ) : Rates I :=
  ⟨fun _ => a,fun _ => b,fun _ => e,u,v,d⟩

noncomputable def counterexampleRates : Rates (Fin 1) :=
  ⟨fun _ => 2,fun _ => 4,fun _ => 1,4,2/9,1/10⟩

noncomputable def counterexampleState (z : ℝ) : State (Fin 1) :=
  ⟨fun _ => 2,fun _ => 10/(z+2),z,(4*z+(2/9)*z^2)/(21/10)⟩

def TransportedForwardSolution {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (X : ℝ → State I) : Prop :=
  ContinuousOn (fun t => coordinates (X t)) (Set.Ici 0) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => coordinates (X s))
    (abSourceDerivative p sa sb (X t)) (Set.Ici 0) t) ∧
  ∀ t, 0 ≤ t → (X t).Positive

def TransportedUniqueForwardFrom {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x0 : State I) (X : ℝ → State I) : Prop :=
  X 0=x0 ∧ TransportedForwardSolution p sa sb X ∧
  ∀ Y, Y 0=x0 → TransportedForwardSolution p sa sb Y → ∀ t, 0 ≤ t → Y t=X t

def TransportedLocallyExponentiallyStable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (xstar : State I) : Prop :=
  ∃ rho C alpha : ℝ,0 < rho ∧ 0 < C ∧ 0 < alpha ∧
    ∀ x0 : State I,x0.Positive → ‖coordinates x0-coordinates xstar‖ < rho →
      ∃ X,TransportedUniqueForwardFrom p sa sb x0 X ∧ ∀ t,0 ≤ t →
        ‖coordinates (X t)-coordinates xstar‖ ≤
          C*Real.exp (-alpha*t)*‖coordinates x0-coordinates xstar‖

end SharedResourceSubmission
