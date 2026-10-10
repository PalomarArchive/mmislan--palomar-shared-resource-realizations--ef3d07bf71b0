module
public import proofs.SharedResourceRealizations.Source
public import proofs.SharedResourceRealizations.Circulation

@[expose] public section

namespace SharedResourceRealizations

def projectionSpecies {I : Type*} (i : I) : Fin 4 → Species I :=
  ![.inl (i,0),.inl (i,1),.inr 0,.inr 1]
noncomputable def projected {I : Type*} [DecidableEq I] (i : I) (c : Complex I) (k : Fin 4) : ℝ :=
  complexes c (projectionSpecies i k)
def currentUsesZ {I : Type*} : Complex I → Bool
  | .inl (_,k) => decide (k=1 ∨ k=3)
  | .inr k => decide (k=0)
noncomputable def currentH {I : Type*} (c : Complex I) : Fin 4 → ℝ :=
  if currentUsesZ c then ![0,0,1,0] else ![0,1,0,0]
noncomputable def currentP {I : Type*} [DecidableEq I] (i : I) (c : Complex I) : ℝ :=
  -min (projected i c 1) (projected i c 2)

theorem current_active {I : Type*} [DecidableEq I] (i : I) (c : Complex I) :
    (if currentUsesZ c then projected i c 2 else projected i c 1) =
      min (projected i c 1) (projected i c 2) := by
  rcases c with ⟨j,k⟩ | k
  · by_cases h : j=i <;> fin_cases k <;>
      simp [currentUsesZ,projected,projectionSpecies,complexes,exponents,privateExponents,privateZ,h]
  · fin_cases k <;> norm_num [currentUsesZ,projected,projectionSpecies,complexes,exponents,sharedExponents]

theorem current_support {I : Type*} [DecidableEq I] (i : I) (c t : Complex I) :
    0 ≤ (∑ k, currentH c k*(projected i t k-projected i c k))+currentP i t-currentP i c := by
  have hc := current_active i c
  by_cases h : currentUsesZ c = true
  · simp only [h,ite_true] at hc
    simp [currentH,h,currentP,Fin.sum_univ_succ]
    linarith [min_le_right (projected i t 1) (projected i t 2)]
  · have hf : currentUsesZ c = false := Bool.eq_false_iff.mpr h
    simp only [hf,Bool.false_eq_true,ite_false] at hc
    simp [currentH,hf,currentP,Fin.sum_univ_succ]
    linarith [min_le_left (projected i t 1) (projected i t 2)]

theorem current_evaluation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (i : I) :
    (∑ c, ∑ k, currentH c k*(activity x c*coefficient p c (projectionSpecies i k))) =
      x.A i-x.B i*x.z := by
  simp [currentH,currentUsesZ,activity,coefficient,projectionSpecies,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.sum_add_distrib]
  ring

/-- Directed B-transfer does not change this dual: every B source uses z. -/
theorem b_transfer_current_zero {I : Type*} [DecidableEq I]
    (i j l : I) (t : ℝ) :
    (∑ k, currentH (.inl (j,1)) k*t*
      (projected i (.inl (l,1)) k-projected i (.inl (j,1)) k))=0 := by
  simp [currentH,currentUsesZ,projected,projectionSpecies,complexes,exponents,privateZ,
    Fin.sum_univ_succ]

end SharedResourceRealizations
