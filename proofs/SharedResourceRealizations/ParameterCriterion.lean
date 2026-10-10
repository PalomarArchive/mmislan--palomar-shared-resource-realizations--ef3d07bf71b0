module
public import proofs.SharedResourceRealizations.ScalarReconstruction
public import proofs.SharedResourceRealizations.QuadraticCut
public import proofs.SharedResourceRealizations.LowerCut
public import proofs.SharedResourceRealizations.ScalarMonotone
public import proofs.SharedResourceRealizations.LiteralWitness

@[expose] public section

namespace SharedResourceRealizations

noncomputable def lowerEndpoint {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) : ℝ :=
  max (resourceCut p) (Finset.univ.sup' Finset.univ_nonempty (lowerCut p))
noncomputable def upperEndpoint {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (upperCut p)
def EndpointTest {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) : Prop :=
  lowerEndpoint p ≤ upperEndpoint p ∧ residual p (lowerEndpoint p) ≤ 0 ∧
    0 ≤ residual p (upperEndpoint p)

theorem lowerEndpoint_nonneg {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) :
    0 ≤ lowerEndpoint p := le_trans (resourceCut_nonneg p) (le_max_left _ _)

theorem lowerEndpoint_resource {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) :
    resourceCut p ≤ lowerEndpoint p := le_max_left _ _

theorem lowerEndpoint_le_iff {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) (z : ℝ) :
    lowerEndpoint p ≤ z ↔ resourceCut p ≤ z ∧ ∀ i, lowerCut p i ≤ z := by
  simp [lowerEndpoint,Finset.sup'_le_iff]

theorem le_upperEndpoint_iff {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) (z : ℝ) :
    z ≤ upperEndpoint p ↔ ∀ i, z ≤ upperCut p i := by
  simp [upperEndpoint,Finset.le_inf'_iff]

theorem endpoint_root {I : Type*} [Fintype I] [Nonempty I] (p : Rates I) (hp : p.Positive)
    (ht : EndpointTest p) : ∃ z, 0 < z ∧ lowerEndpoint p ≤ z ∧ z ≤ upperEndpoint p ∧ residual p z=0 := by
  have hc : ContinuousOn (residual p) (Set.Icc (lowerEndpoint p) (upperEndpoint p)) :=
    (residual_continuousOn p).mono (fun z hz => le_trans (lowerEndpoint_nonneg p) hz.1)
  obtain ⟨z,hz,hr⟩ := intermediate_value_Icc ht.1 hc (show 0 ∈ Set.Icc
    (residual p (lowerEndpoint p)) (residual p (upperEndpoint p)) from ⟨ht.2.1,ht.2.2⟩)
  have hz0 : 0 ≤ z := le_trans (lowerEndpoint_nonneg p) hz.1
  have hzp : 0 < z := by
    by_contra h
    have hze : z=0 := by linarith
    subst z
    linarith [residual_zero_negative p hp]
  exact ⟨z,hzp,hz.1,hz.2,hr⟩

theorem shared_parameter_characterization {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Rates I) (hp : p.Positive) : DisguisedToric p ↔ EndpointTest p := by
  constructor
  · rintro ⟨x,hx,hreal⟩
    obtain ⟨hs,hbudget⟩ := (shared_state_characterization p x hp hx).mp hreal
    have hxrec := stationary_reconstruction p hp x hx hs
    have hr : residual p x.z=0 := by
      apply (scalar_stationary_iff p hp x.z hx.2.1.le).mp
      simpa only [← hxrec] using hs
    have hK : ∀ i, 0 ≤ reducedK p i x.z := by
      intro i
      have h := (hbudget i).1
      have hA := congrArg (fun y : State I => y.A i) hxrec
      have hB := congrArg (fun y : State I => y.B i) hxrec
      dsimp [scalarState] at hA hB
      simpa only [hA,hB,reducedK,mul_comm x.z] using h
    have hJ : ∀ i, p.e i*(reducedB p i x.z-(reducedA p i x.z)^2) ≤ reducedB p i x.z := by
      intro i
      have h := (hbudget i).2
      have hA := congrArg (fun y : State I => y.A i) hxrec
      have hB := congrArg (fun y : State I => y.B i) hxrec
      dsimp [scalarState] at hA hB
      simpa only [hA,hB] using h
    have hG : 0 ≤ sharedG p x.z := by
      have hn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hK i)
      unfold residual at hr
      linarith
    have hresource := (resourceCut_iff p hp x.z hx.2.1).mp hG
    have hL : lowerEndpoint p ≤ x.z := (lowerEndpoint_le_iff p x.z).mpr
      ⟨hresource,fun i => (reservoir_cut_iff p hp i x.z hx.2.1.le).mp (hJ i)⟩
    have hU : x.z ≤ upperEndpoint p := (le_upperEndpoint_iff p x.z).mpr
      (fun i => (current_cut_iff p hp i x.z hx.2.1.le).mp (hK i))
    refine ⟨le_trans hL hU,?_,?_⟩
    · have h := residual_monotone p hp _ _ (lowerEndpoint_resource p) hL
      linarith
    · have h := residual_monotone p hp _ _ hresource hU
      linarith
  · intro ht
    obtain ⟨z,hz,hL,hU,hr⟩ := endpoint_root p hp ht
    have hx := scalarState_positive p hp z hz
    have hs := (scalar_stationary_iff p hp z hz.le).mpr hr
    refine ⟨scalarState p z,hx,(shared_state_characterization p _ hp hx).mpr ⟨hs,?_⟩⟩
    have hl := (lowerEndpoint_le_iff p z).mp hL
    have hu := (le_upperEndpoint_iff p z).mp hU
    intro i
    exact ⟨by simpa [scalarState,reducedK,mul_comm] using
        (current_cut_iff p hp i z hz.le).mpr (hu i),
      (reservoir_cut_iff p hp i z hz.le).mpr (hl.2 i)⟩

end SharedResourceRealizations
