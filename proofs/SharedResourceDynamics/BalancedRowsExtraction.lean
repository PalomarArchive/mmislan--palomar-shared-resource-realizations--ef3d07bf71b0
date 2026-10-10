module
public import proofs.SharedResourceRealizations.PublicationMain

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

theorem balanced_rows_total_zero {C S : Type*} [Fintype C]
    (y b : C → S → ℝ) (m : C → ℝ) (q : C → C → ℝ)
    (hq : BalancedRows y (fun c s => m c*b c s) q) (s : S) :
    (∑ c,m c*b c s)=0 := by
  calc
    _ = ∑ c,∑ t,q c t*(y t s-y c s) := by simp_rw [hq.2.2]
    _ = 0 := DisguisedToricAssemblies.circulation_potential q (fun c => y c s) hq.2.1

/-- Arbitrary auxiliary complexes are eliminated using the preserved source
reduction theorem. The result is an actual balanced circulation on the
original complexes, with the original coefficient rows. -/
theorem natural_realizable_balanced_rows {I : Type*} [Fintype I] [DecidableEq I]
    (x : State I) (hx : x.Positive) (b : Complex I → Species I → ℝ)
    (h : NaturalRealizableFor x b) :
    ∃ q : Complex I → Complex I → ℝ,
      BalancedRows complexes (fun c s => activity x c*b c s) q := by
  obtain ⟨n,z,l,hc⟩ := (natural_realizable_iff_coefficients x hx b).mp h
  obtain ⟨q,hn,hd,hb,hr⟩ :=
    (ordinary_flux_equivalence _ _ _ (extendedActivity_positive x hx z)).mp ⟨l,hc⟩
  have hrow : ∀ c s,extendedActivity x z c*Sum.elim b (fun _ _ => 0) c s=
      Sum.elim (fun c s => activity x c*b c s) (fun _ _ => 0) c s := by
    intro c s
    cases c <;> simp [extendedActivity]
  have hh : BalancedRows (extendedComplexes z)
      (Sum.elim (fun c s => activity x c*b c s) (fun _ _ => 0)) q :=
    ⟨hn,hb,fun c s => by rw [hr,hrow]⟩
  exact source_reduction complexes (fun c s => activity x c*b c s)
    (fun j s => (z j s:ℝ)) q hh

theorem ab_coefficient_zero_transport {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) : abCoefficient p (fun _ _ => 0) (fun _ _ => 0)=coefficient p := by
  funext c s
  simp [abCoefficient,aCoefficient,aTransportRows,bTransportRows,aTransport,bTransport,edgeMatrix]

theorem coefficient_annihilator_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (ell : Species I → ℝ)
    (h : ∀ c,∑ s,ell s*coefficient p c s=0) : ell=0 := by
  apply ab_coefficient_annihilator_eq_zero p hp (fun _ _ => 0) (fun _ _ => 0) ell
  simpa only [ab_coefficient_zero_transport] using h

end SharedResourceDynamics
