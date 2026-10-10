module
public import proofs.SharedResourceRealizations.Source
public import proofs.CoreCouplingCAC.SourceAdapter

@[expose] public section

namespace SharedResourceRealizations

theorem coefficient_annihilator_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (hp : p.Positive) (ell : Species I → ℝ)
    (h : ∀ c, ∑ s, ell s*coefficient p c s=0) : ell=0 := by
  have hz := h (.inr 1)
  have hzz := h (.inr 3)
  simp [coefficient,Fintype.sum_sum_type,Fin.sum_univ_succ] at hz hzz
  have h1 : ell (.inr 1)=ell (.inr 0) := by nlinarith [hp.2.1]
  have h2 : ell (.inr 1)=2*ell (.inr 0) := by nlinarith [hp.2.2.1]
  have hzero : ell (.inr 0)=0 ∧ ell (.inr 1)=0 := by constructor <;> linarith
  funext s
  rcases s with ⟨i,k⟩ | k
  · have ha := h (.inl (i,0))
    have hbz := h (.inl (i,2))
    simp [coefficient,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,
      hzero.1] at ha hbz
    fin_cases k
    · change ell (.inl (i,0))=0
      linarith
    · change ell (.inl (i,1))=0
      linarith
  · fin_cases k
    · exact hzero.1
    · exact hzero.2

noncomputable def singleRates (p : Rates (Fin 1)) : CoreCouplingCAC.Rates :=
  ⟨p.a 0,p.b 0,p.u,p.v,p.e 0,p.d⟩
noncomputable def singleState (x : State (Fin 1)) : CoreCouplingCAC.State :=
  ⟨x.A 0,x.B 0,x.z,x.H⟩
def projectionSpeciesForSingle : Fin 4 → Species (Fin 1) :=
  ![.inl (0,0),.inl (0,1),.inr 0,.inr 1]

theorem single_source_correspondence (p : Rates (Fin 1)) (x : State (Fin 1)) :
    (fun k => sourceDerivative p x (projectionSpeciesForSingle k)) =
      CoreCouplingCAC.sourceDerivative (singleRates p) (singleState x) := by
  funext k
  rw [literal_source_adapter,CoreCouplingCAC.literal_source_adapter]
  fin_cases k <;> simp [projectionSpeciesForSingle,singleRates,singleState,
    fA,fB,fZ,fH,CoreCouplingCAC.fA,CoreCouplingCAC.fB,CoreCouplingCAC.fZ,
    CoreCouplingCAC.fH] <;> ring

end SharedResourceRealizations
