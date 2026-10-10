module
public import Mathlib
@[expose] public section

/-! Independent ordinary definitions. Natural complexes are exponent vectors
on the existing species; auxiliary vertices introduce no dynamical species.
Zero rates are absent edges. Field equality is at every positive state.
EndpointTest uses the explicit radical/rational cuts defined below. -/
namespace SharedResourceRealizations

/-- The 2|I| private species A_i,B_i together with resource z and buffer H. -/
abbrev Species (I : Type*) := (I × Fin 2) ⊕ Fin 2
/-- Labels for A_i,B_i,B_i z,A_i² and the shared vertices 1,z,H,z². -/
abbrev Complex (I : Type*) := (I × Fin 4) ⊕ Fin 4
/-- The eight displayed private reactions per module and five shared reactions. -/
abbrev Channel (I : Type*) := (I × Fin 8) ⊕ Fin 5
/-- The constant input, exchange, resource and buffer parameters of the original ODE. -/
structure Rates (I : Type*) where
  a : I → ℝ
  b : I → ℝ
  e : I → ℝ
  u : ℝ
  v : ℝ
  d : ℝ
/-- Strict positivity of every original kinetic parameter. -/
def Rates.Positive {I : Type*} (p : Rates I) : Prop :=
  (∀ i, 0 < p.a i ∧ 0 < p.b i ∧ 0 < p.e i) ∧ 0 < p.u ∧ 0 < p.v ∧ 0 < p.d
/-- The private concentrations and the two shared concentrations. -/
structure State (I : Type*) where
  A : I → ℝ
  B : I → ℝ
  z : ℝ
  H : ℝ
/-- Strict positivity of every species concentration. -/
def State.Positive {I : Type*} (x : State I) : Prop :=
  (∀ i, 0 < x.A i ∧ 0 < x.B i) ∧ 0 < x.z ∧ 0 < x.H
/-- The full concentration vector in the species coordinate space. -/
def coordinates {I : Type*} (x : State I) : Species I → ℝ
  | .inl (i,k) => (![x.A i,x.B i] : Fin 2 → ℝ) k
  | .inr k => (![x.z,x.H] : Fin 2 → ℝ) k
/-- A/B exponent counts for the four private complex labels. -/
def privateExponents : Fin 4 → Fin 2 → ℕ := ![![1,0],![0,1],![0,1],![2,0]]
/-- The resource exponent in a private complex; only B_i z contains z. -/
def privateZ : Fin 4 → ℕ := ![0,0,1,0]
/-- Resource/buffer exponents for the shared vertices 1,z,H,z². -/
def sharedExponents : Fin 4 → Fin 2 → ℕ := ![![0,0],![1,0],![0,1],![2,0]]
/-- Natural exponent vector of each original complex on the existing species. -/
def exponents {I : Type*} [DecidableEq I] : Complex I → Species I → ℕ
  | .inl (i,k), .inl (j,s) => if i=j then privateExponents k s else 0
  | .inl (_,k), .inr s => if s=0 then privateZ k else 0
  | .inr _, .inl _ => 0
  | .inr k, .inr s => sharedExponents k s
/-- The same original exponent vectors viewed as real stoichiometric vectors. -/
noncomputable def complexes {I : Type*} [DecidableEq I] (c : Complex I) (s : Species I) : ℝ := exponents c s
/-- The ordinary monomial of an original complex at a physical state. -/
noncomputable def activity {I : Type*} (x : State I) : Complex I → ℝ
  | .inl (i,k) => (![x.A i,x.B i,x.B i*x.z,x.A i^2] : Fin 4 → ℝ) k
  | .inr k => (![1,x.z,x.H,x.z^2] : Fin 4 → ℝ) k
/-- Source complex labels of the eight displayed private reactions. -/
def privateSource {I : Type*} (i : I) : Fin 8 → Complex I :=
  ![.inl (i,0),.inl (i,2),.inr 0,.inl (i,0),.inr 0,.inl (i,1),.inl (i,1),.inl (i,3)]
/-- Target complex labels of the eight displayed private reactions. -/
def privateTarget {I : Type*} (i : I) : Fin 8 → Complex I :=
  ![.inl (i,2),.inl (i,0),.inl (i,0),.inr 0,.inl (i,1),.inr 0,.inl (i,3),.inl (i,1)]
/-- Source labels of the five displayed resource/buffer reactions. -/
def sharedSource : Fin 5 → Fin 4 := ![1,2,2,3,2]
/-- Target labels of the five displayed resource/buffer reactions. -/
def sharedTarget : Fin 5 → Fin 4 := ![2,1,3,2,0]
/-- Source complex of each displayed original reaction. -/
def channelSource {I : Type*} : Channel I → Complex I :=
  Sum.elim (fun ik => privateSource ik.1 ik.2) (fun k => .inr (sharedSource k))
/-- Target complex of each displayed original reaction. -/
def channelTarget {I : Type*} : Channel I → Complex I :=
  Sum.elim (fun ik => privateTarget ik.1 ik.2) (fun k => .inr (sharedTarget k))
/-- Constant ordinary kinetic rate of each displayed original reaction. -/
noncomputable def channelRate {I : Type*} (p : Rates I) : Channel I → ℝ :=
  Sum.elim (fun ik => (![1,1,p.a ik.1,1,p.b ik.1,1,p.e ik.1,p.e ik.1] : Fin 8 → ℝ) ik.2)
    (fun k => (![p.u,1,1,p.v,p.d] : Fin 5 → ℝ) k)
/-- The polynomial vector-field coefficient at each original monomial. -/
noncomputable def coefficient {I : Type*} [DecidableEq I] (p : Rates I) : Complex I → Species I → ℝ
  | .inl (i,k), .inl (j,s) => if i=j then
      (![![-2,1],![2*p.e i,-(1+p.e i)],![1,-1],![-2*p.e i,p.e i]] : Fin 4 → Fin 2 → ℝ) k s else 0
  | .inl (_,k), .inr s => if s=0 then (![1,0,-1,0] : Fin 4 → ℝ) k else 0
  | .inr k, .inl (i,s) => if k=0 then (![p.a i,p.b i] : Fin 2 → ℝ) s else 0
  | .inr k, .inr s => (![![0,0],![-p.u,p.u],![3,-(2+p.d)],![-2*p.v,p.v]] : Fin 4 → Fin 2 → ℝ) k s
/-- The original mass-action field, summed over the displayed reactions. -/
noncomputable def sourceDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (s : Species I) : ℝ :=
  ∑ r : Channel I, channelRate p r * activity x (channelSource r) *
    (complexes (channelTarget r) s - complexes (channelSource r) s)
/-- The original A_i equation, including input, resource coupling and exchange. -/
noncomputable def fA {I : Type*} (p : Rates I) (x : State I) (i : I) : ℝ :=
  p.a i-2*x.A i+x.B i*x.z+2*p.e i*(x.B i-x.A i^2)
/-- The original B_i equation, including input, resource coupling and exchange. -/
noncomputable def fB {I : Type*} (p : Rates I) (x : State I) (i : I) : ℝ :=
  p.b i+x.A i-(1+x.z)*x.B i-p.e i*(x.B i-x.A i^2)
/-- The original resource equation with all private modules and the buffer. -/
noncomputable def fZ {I : Type*} [Fintype I] (p : Rates I) (x : State I) : ℝ :=
  (∑ i, (x.A i-x.B i*x.z))-p.u*x.z+3*x.H-2*p.v*x.z^2
/-- The original buffer equation. -/
noncomputable def fH {I : Type*} (p : Rates I) (x : State I) : ℝ :=
  p.u*x.z+p.v*x.z^2-(2+p.d)*x.H
/-- All original ODE components vanish at this physical state. -/
def Stationary {I : Type*} [Fintype I] (p : Rates I) (x : State I) : Prop :=
  (∀ i, fA p x i=0 ∧ fB p x i=0) ∧ fZ p x=0 ∧ fH p x=0
/-- Every vertex reaches every other through edges with positive rate. -/
def StronglyConnected {C : Type*} (q : C → C → ℝ) : Prop :=
  ∀ c t, Relation.ReflTransGen (fun c t => 0 < q c t) c t
/-- The ordinary field of constant rates on the original complex labels. -/
noncomputable def auxiliaryDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (l : Complex I → Complex I → ℝ) (x : State I) (s : Species I) : ℝ :=
  ∑ c, ∑ t, l c t*(∏ k, coordinates x k^exponents c k)*
    ((exponents t s : ℝ)-exponents c s)
/-- The ordinary mass-action field on arbitrary finite natural-exponent vertices. -/
noncomputable def naturalField {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (l : C → C → ℝ) (x : S → ℝ) (s : S) : ℝ :=
  ∑ c, ∑ t, l c t*(∏ k, x k^y c k)*((y t s : ℝ)-y c s)
/-- Nonnegative constant rates, zero self-loops, flux balance at m, and field equality on the whole positive orthant. -/
def NaturalCertificate {C S : Type*} [Fintype C] [Fintype S]
    (y : C → S → ℕ) (b : C → S → ℝ) (m : C → ℝ) (l : C → C → ℝ) : Prop :=
  (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
  (∀ c, ∑ t, l c t*m c=∑ t, l t c*m t) ∧
  (∀ x : S → ℝ, (∀ s, 0 < x s) → ∀ s,
    naturalField y l x s=∑ c, b c s*(∏ k, x k^y c k))
/-- Physical monomials at all original and auxiliary complexes on the same species. -/
noncomputable def extendedActivity {I : Type*} [Fintype I] {n : ℕ}
    (x : State I) (z : Fin n → Species I → ℕ) : Complex I ⊕ Fin n → ℝ :=
  Sum.elim (activity x) (fun j => ∏ s, coordinates x s^z j s)
/-- An arbitrary finite number of additional distinct natural-exponent complexes on the existing species, with an ordinary complex-balanced field certificate. -/
def NaturalRealizableFor {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (b : Complex I → Species I → ℝ) : Prop :=
  ∃ n, ∃ z : Fin n → Species I → ℕ,
    Function.Injective (Sum.elim exponents z) ∧
      ∃ l : (Complex I ⊕ Fin n) → (Complex I ⊕ Fin n) → ℝ,
        NaturalCertificate (Sum.elim exponents z) (Sum.elim b (fun _ _ => 0)) (extendedActivity x z) l
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- The explicit module lower cut; exchange rates at most one impose no positive lower cut. -/
noncomputable def lowerCut {I : Type*} (p : Rates I) (i : I) : ℝ :=
  if p.e i ≤ 1 then 0 else
    (p.a i+2*p.b i)*(p.e i-1)/(p.e i*(p.a i+p.b i)^2)-2
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- The nonnegative resource cut in the untransported endpoint test. -/
noncomputable def resourceCut {I : Type*} (p : Rates I) : ℝ :=
  max 0 (p.u*(1-p.d)/(p.v*(1+2*p.d)))
/-- The maximum of the resource cut and all private module lower cuts. -/
noncomputable def lowerEndpoint {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) : ℝ :=
  max (resourceCut p) (Finset.univ.sup' Finset.univ_nonempty (lowerCut p))
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- The displayed radical expression for the positive quadratic cut. -/
noncomputable def quadraticCut (p q t : ℝ) : ℝ :=
  (-q+Real.sqrt (q^2-4*p*t))/(2*p)
/-- The quadratic coefficient defining a private module upper cut. -/
noncomputable def cutP {I : Type*} (p : Rates I) (i : I) : ℝ :=
  p.b i+p.e i*(p.a i+2*p.b i)^2
/-- The linear coefficient defining a private module upper cut. -/
noncomputable def cutQ {I : Type*} (p : Rates I) (i : I) : ℝ :=
  (3-p.e i)*(p.a i+2*p.b i)-4*(p.a i+p.b i)
/-- The constant coefficient defining a private module upper cut. -/
noncomputable def cutT {I : Type*} (p : Rates I) (i : I) : ℝ :=
  -2*p.a i-2*p.e i*(p.a i+2*p.b i)
/-- The explicit radical upper cut for a private module. -/
noncomputable def upperCut {I : Type*} (p : Rates I) (i : I) : ℝ :=
  quadraticCut (cutP p i) (cutQ p i) (cutT p i)
/-- The minimum of the private module upper cuts. -/
noncomputable def upperEndpoint {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (upperCut p)
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- The positive solution of e A²+A=T, in a stable radical form. -/
noncomputable def positiveRoot (e T : ℝ) : ℝ :=
  2*T/(1+Real.sqrt (1+4*e*T))
/-- B_i reconstructed from the stationary private equations at resource z. -/
noncomputable def reducedB {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  (p.a i+2*p.b i)/(z+2)
/-- The scalar right-hand side for the reduced private A_i equation. -/
noncomputable def privateT {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  p.a i+p.b i+(p.e i-1)*reducedB p i z
/-- The positive A_i reconstructed at resource z. -/
noncomputable def reducedA {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  positiveRoot (p.e i) (privateT p i z)
/-- The reconstructed local current A_i-z B_i. -/
noncomputable def reducedK {I : Type*} (p : Rates I) (i : I) (z : ℝ) : ℝ :=
  reducedA p i z-z*reducedB p i z
/-- The shared resource/buffer current after stationary buffer elimination. -/
noncomputable def sharedG {I : Type*} (p : Rates I) (z : ℝ) : ℝ :=
  (p.v*(1+2*p.d)*z^2-p.u*(1-p.d)*z)/(2+p.d)
/-- The scalar resource residual after reconstructing all private concentrations. -/
noncomputable def residual {I : Type*} [Fintype I] (p : Rates I) (z : ℝ) : ℝ :=
  sharedG p z-∑ i, reducedK p i z
/-- An ordered cut interval and the two explicit residual endpoint signs. -/
def EndpointTest {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) : Prop :=
  lowerEndpoint p ≤ upperEndpoint p ∧ residual p (lowerEndpoint p) ≤ 0 ∧
    0 ≤ residual p (upperEndpoint p)
/-- Combine labelled reactions into the total constant rate for each ordered vertex pair. -/
noncomputable def edgeMatrix {C E : Type*} [Fintype E] [DecidableEq C]
    (s t : E → C) (q : E → ℝ) (i j : C) : ℝ :=
  ∑ r, if s r=i ∧ t r=j then q r else 0
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- Constant directed B_i-to-B_j rates on the original complex vertices. -/
noncomputable def bTransport {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) : Complex I → Complex I → ℝ :=
  edgeMatrix (fun ij : I × I => .inl (ij.1,1)) (fun ij => .inl (ij.2,1)) (fun ij => t ij.1 ij.2)
/-- Polynomial coefficient increments contributed by B transport. -/
noncomputable def bTransportRows {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  ∑ v, bTransport t c v*(complexes v s-complexes c s)
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- Constant directed A_i-to-A_j rates on the original complex vertices. -/
noncomputable def aTransport {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) : Complex I → Complex I → ℝ :=
  edgeMatrix (fun ij : I × I => .inl (ij.1,0)) (fun ij => .inl (ij.2,0)) (fun ij => t ij.1 ij.2)
/-- Polynomial coefficient increments contributed by A transport. -/
noncomputable def aTransportRows {I : Type*} [Fintype I] [DecidableEq I]
    (t : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  ∑ v, aTransport t c v*(complexes v s-complexes c s)
/-- Original field coefficients augmented by A transport. -/
noncomputable def aCoefficient {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sigma : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  coefficient p c s+aTransportRows sigma c s
/-- Original field coefficients augmented by simultaneous A and B transport. -/
noncomputable def abCoefficient {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (c : Complex I) (s : Species I) : ℝ :=
  aCoefficient p sa c s+bTransportRows sb c s
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- The original field plus literal directed A-species transfer reactions. -/
noncomputable def aSourceDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sigma : I → I → ℝ) (x : State I) (s : Species I) : ℝ :=
  sourceDerivative p x s+∑ ij : I × I, sigma ij.1 ij.2*x.A ij.1*
    (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s)
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- The original field plus literal simultaneous A- and B-species transfer reactions. -/
noncomputable def abSourceDerivative {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : State I) (s : Species I) : ℝ :=
  aSourceDerivative p sa x s+∑ ij : I × I, sb ij.1 ij.2*x.B ij.1*
    (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s)
/-- Incoming minus outgoing transfer flux at a module. -/
noncomputable def transferNet {I : Type*} [Fintype I] (t : I → I → ℝ) (i : I) : ℝ :=
  (∑ j, t j i)-(∑ j, t i j)
/-- Stationarity of the original equations with the specified A/B transfer fluxes. -/
def ABStationary {I : Type*} [Fintype I]
    (p : Rates I) (x : State I) (ta tb : I → I → ℝ) : Prop :=
  (∀ i, fA p x i+transferNet ta i=0 ∧ fB p x i+transferNet tb i=0) ∧ fZ p x=0 ∧ fH p x=0
/-- A-transfer rates times the physical source A concentration. -/
noncomputable def transferFlux {I : Type*} (sigma : I → I → ℝ) (x : State I) (i j : I) : ℝ :=
  sigma i j*x.A i
/-- B-transfer rates times the physical source B concentration. -/
noncomputable def bTransferFlux {I : Type*} (sigma : I → I → ℝ) (x : State I) (i j : I) : ℝ :=
  sigma i j*x.B i
run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- The sharing specialization a_i=b_i=1/8, e_i=2, d=1. -/
noncomputable def sharingRates (I : Type*) (u v : ℝ) : Rates I :=
  ⟨fun _ => 1/8,fun _ => 1/8,fun _ => 2,u,v,1⟩
/-- The explicit positive two-module equality state for u=1 and v=1/4. -/
noncomputable def sharingBoundary : State (Fin 2) :=
  ⟨fun _ => 1/4,fun _ => 1/8,1,5/12⟩

end SharedResourceRealizations

namespace SharedResourceSubmission
open SharedResourceRealizations
open scoped Topology

run_cmd Lean.modifyEnv fun env =>
  Lean.Meta.auxLemmasExt.modifyState env (fun _ => {})

/-- A positive classical forward solution of the original ordinary field,
with the one-sided derivative at t=0. No supplied equilibrium or stability
certificate enters this trajectory predicate. -/
def ForwardSolution {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (X : ℝ → State I) : Prop :=
  ContinuousOn (fun t => coordinates (X t)) (Set.Ici 0) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => coordinates (X s))
    (sourceDerivative p (X t)) (Set.Ici 0) t) ∧
  ∀ t, 0 ≤ t → (X t).Positive

/-- One global positive solution and uniqueness among all positive forward
solutions from the same initial state. -/
def UniqueForwardFrom {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x0 : State I) (X : ℝ → State I) : Prop :=
  X 0=x0 ∧ ForwardSolution p X ∧
  ∀ Y, Y 0=x0 → ForwardSolution p Y → ∀ t, 0 ≤ t → Y t=X t

/-- A quantitative nonlinear estimate. All constants are selected before
the initial condition, and a global solution is concluded. -/
def LocallyExponentiallyStable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (xstar : State I) : Prop :=
  ∃ rho C alpha : ℝ, 0 < rho ∧ 0 < C ∧ 0 < alpha ∧
  ∀ x0 : State I, x0.Positive → ‖coordinates x0-coordinates xstar‖ < rho →
    ∃ X, UniqueForwardFrom p x0 X ∧ ∀ t, 0 ≤ t →
      ‖coordinates (X t)-coordinates xstar‖ ≤
        C*Real.exp (-alpha*t)*‖coordinates x0-coordinates xstar‖

/-- Lyapunov instability with a fixed exit radius and arbitrarily close
positive initial data; the witnesses solve the actual global ODE. -/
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

theorem realization_core {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    (∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧ StronglyConnected l ∧
      (∀ x, auxiliaryDerivative l x=sourceDerivative p x)) ∧
    (∀ x : State I, x.Positive → (NaturalRealizableFor x (coefficient p) ↔
      Stationary p x ∧ ∀ i, 0 ≤ x.A i-x.B i*x.z ∧
        p.e i*(x.B i-x.A i^2) ≤ x.B i)) ∧
    ((∃ x : State I, x.Positive ∧ NaturalRealizableFor x (coefficient p)) ↔ EndpointTest p) ∧
    (EndpointTest p → ∃ x : State I, x.Positive ∧ ∃ l : Complex I → Complex I → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ t, l c t*activity x c=∑ t, l t c*activity x t) ∧
      (∀ y, auxiliaryDerivative l y=sourceDerivative p y)) ∧
    (∀ sa sb : I → I → ℝ, (∀ i j, 0 ≤ sa i j) → (∀ i j, 0 ≤ sb i j) →
      (∀ i, sa i i=0) → (∀ i, sb i i=0) → ∀ x : State I, x.Positive →
      (NaturalRealizableFor x (abCoefficient p sa sb) ↔
        ABStationary p x (transferFlux sa x) (bTransferFlux sb x) ∧
          ∀ i, 0 ≤ x.A i-x.B i*x.z ∧ p.e i*(x.B i-x.A i^2) ≤ x.B i)) ∧
    (∀ sa sb : I → I → ℝ, (∀ i j, 0 ≤ sa i j) → (∀ i j, 0 ≤ sb i j) →
      (∀ i, sa i i=0) → (∀ i, sb i i=0) → ∀ x : State I, x.Positive →
      ABStationary p x (transferFlux sa x) (bTransferFlux sb x) →
      (∀ i, 0 ≤ x.A i-x.B i*x.z) → (∀ i, p.e i*(x.B i-x.A i^2) ≤ x.B i) →
      ∃ l : Complex I → Complex I → ℝ,
        (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
        (∀ c, ∑ t, l c t*activity x c=∑ t, l t c*activity x t) ∧
        (∀ y, auxiliaryDerivative l y=abSourceDerivative p sa sb y)) ∧
    (∀ sa sb : I → I → ℝ, ∀ ell : Species I → ℝ,
      (∀ c, ∑ s, ell s*abCoefficient p sa sb c s=0) → ell=0) := by
  sorry

theorem sharing_threshold {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (∃ x : State I, x.Positive ∧ NaturalRealizableFor x (coefficient (sharingRates I u v))) ↔
      v ≤ (Fintype.card I : ℝ)/8 := by
  sorry

/-- Positivity and the literal ordinary witness are both part of equality. -/
theorem sharing_equality_witness : sharingBoundary.Positive ∧
    Stationary (sharingRates (Fin 2) 1 (1/4)) sharingBoundary ∧
    NaturalRealizableFor sharingBoundary (coefficient (sharingRates (Fin 2) 1 (1/4))) ∧
    ∃ l : Complex (Fin 2) → Complex (Fin 2) → ℝ,
      (∀ c t, 0 ≤ l c t) ∧ (∀ c, l c c=0) ∧
      (∀ c, ∑ t,l c t*activity sharingBoundary c=∑ t,l t c*activity sharingBoundary t) ∧
      ∀ y, auxiliaryDerivative l y=sourceDerivative (sharingRates (Fin 2) 1 (1/4)) y := by
  sorry

theorem unique_positive_equilibrium {I : Type*} [Fintype I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) (hd : 1 ≤ p.d) :
    ∃! x : State I, x.Positive ∧ Stationary p x := by
  sorry

/-- The compact positive trap is chosen before the initial condition; each
compact family of initial states has one deadline. -/
theorem uniform_permanence {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) :
    ∃ K : Set (Species I → ℝ), K.Nonempty ∧ IsCompact K ∧
      (∀ y ∈ K, ∀ s, 0 < y s) ∧
      ∀ Q : Set (State I), IsCompact (coordinates '' Q) →
        (∀ x ∈ Q,x.Positive) → ∃ T : ℝ, 0 ≤ T ∧
          ∀ x0 ∈ Q, ∃ X, UniqueForwardFrom p x0 X ∧
            ∀ t, T ≤ t → coordinates (X t) ∈ K := by
  sorry

theorem homogeneous_nonlinear_stability {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (a b e u v d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hu : 0 < u)
    (hv : 0 < v) (hd : 1 ≤ d) (xstar : State I)
    (hx : xstar.Positive) (hs : Stationary (homogeneousRates I a b e u v d) xstar) :
    LocallyExponentiallyStable (homogeneousRates I a b e u v d) xstar := by
  sorry

theorem complex_balanced_global_convergence {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (xstar : State I) (hx : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (coefficient p)) :
    ∀ x0 : State I, x0.Positive → ∃ X, UniqueForwardFrom p x0 X ∧
      Filter.Tendsto (fun t => coordinates (X t)) Filter.atTop (𝓝 (coordinates xstar)) := by
  sorry

theorem exact_bistability_and_instability : counterexampleRates.Positive ∧
    (∀ x : State (Fin 1), x.Positive →
      (Stationary counterexampleRates x ↔
        x=counterexampleState (3/2) ∨ x=counterexampleState 3 ∨ x=counterexampleState 7)) ∧
    (counterexampleState (3/2)).Positive ∧ (counterexampleState 3).Positive ∧
    (counterexampleState 7).Positive ∧
    LocallyExponentiallyStable counterexampleRates (counterexampleState (3/2)) ∧
    LocallyExponentiallyStable counterexampleRates (counterexampleState 7) ∧
    Unstable counterexampleRates (counterexampleState 3) := by
  sorry


/-- Positive forward trajectories of the simultaneously transported field. -/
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

theorem transported_uniform_permanence {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (sa sb : I → I → ℝ) (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j)
    (hda : ∀ i,sa i i=0) (hdb : ∀ i,sb i i=0) :
    ∃ K : Set (Species I → ℝ), K.Nonempty ∧ IsCompact K ∧
      (∀ y ∈ K,∀ s,0 < y s) ∧
      ∀ Q : Set (State I), IsCompact (coordinates '' Q) →
        (∀ x ∈ Q,x.Positive) → ∃ T : ℝ,0 ≤ T ∧ ∀ x0 ∈ Q,
          ∃ X, TransportedUniqueForwardFrom p sa sb x0 X ∧
            ∀ t,T ≤ t → coordinates (X t) ∈ K := by
  sorry

theorem transported_complex_balanced_global_convergence {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (sa sb : I → I → ℝ) (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j)
    (hda : ∀ i,sa i i=0) (hdb : ∀ i,sb i i=0)
    (xstar : State I) (hx : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb)) :
    ∀ x0 : State I,x0.Positive → ∃ X,TransportedUniqueForwardFrom p sa sb x0 X ∧
      Filter.Tendsto (fun t => coordinates (X t)) Filter.atTop (𝓝 (coordinates xstar)) := by
  sorry

def TransportedLocallyExponentiallyStable {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (xstar : State I) : Prop :=
  ∃ rho C alpha : ℝ,0 < rho ∧ 0 < C ∧ 0 < alpha ∧
    ∀ x0 : State I,x0.Positive → ‖coordinates x0-coordinates xstar‖ < rho →
      ∃ X,TransportedUniqueForwardFrom p sa sb x0 X ∧ ∀ t,0 ≤ t →
        ‖coordinates (X t)-coordinates xstar‖ ≤
          C*Real.exp (-alpha*t)*‖coordinates x0-coordinates xstar‖

theorem transported_complex_balanced_nonlinear_stability {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (sa sb : I → I → ℝ) (hsa : ∀ i j,0 ≤ sa i j) (hsb : ∀ i j,0 ≤ sb i j)
    (hda : ∀ i,sa i i=0) (hdb : ∀ i,sb i i=0)
    (xstar : State I) (hx : xstar.Positive)
    (hcb : NaturalRealizableFor xstar (abCoefficient p sa sb)) :
    TransportedLocallyExponentiallyStable p sa sb xstar := by
  sorry

end SharedResourceSubmission
