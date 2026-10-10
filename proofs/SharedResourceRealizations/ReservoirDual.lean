module
public import proofs.SharedResourceRealizations.CurrentDual
public import proofs.DisguisedToricAssemblies.CACSufficient

@[expose] public section

namespace SharedResourceRealizations

def reservoirH : Fin 8 → Fin 4 → ℝ :=
  ![![1,1,0,1],![1,1,0,1],![-1,-1,0,1],![1,1,0,1],
    ![1,1,0,1],![1,1,-1,-1],![-1,-1,1,1],![-1,-1,1,1]]
def reservoirP : Fin 8 → ℝ := ![0,-1,-1,0,-1,0,-1,0]
def projectionIndex {I : Type*} [DecidableEq I] (i : I) : Complex I → Fin 8
  | .inl (j,k) => if j=i then (![1,6,2,7] : Fin 4 → Fin 8) k
      else if k=2 then 3 else 0
  | .inr k => (![0,3,4,5] : Fin 4 → Fin 8) k

theorem projected_index {I : Type*} [DecidableEq I] (i : I) (c : Complex I) :
    projected i c = DisguisedToricAssemblies.complexes (projectionIndex i c) := by
  funext l
  rcases c with ⟨j,k⟩ | k
  · by_cases h : j=i <;> fin_cases k <;> fin_cases l <;>
      norm_num [projected,projectionSpecies,projectionIndex,complexes,exponents,
        privateExponents,privateZ,DisguisedToricAssemblies.complexes,h]
  · fin_cases k <;> fin_cases l <;>
      norm_num [projected,projectionSpecies,projectionIndex,complexes,exponents,
        sharedExponents,DisguisedToricAssemblies.complexes]

theorem reservoir_finite_support (i j : Fin 8) :
    0 ≤ (∑ k, reservoirH i k*(DisguisedToricAssemblies.complexes j k-
      DisguisedToricAssemblies.complexes i k))+reservoirP j-reservoirP i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [reservoirH,reservoirP,DisguisedToricAssemblies.complexes,Fin.sum_univ_succ]

theorem reservoir_support {I : Type*} [DecidableEq I] (i : I) (c t : Complex I) :
    0 ≤ (∑ k, reservoirH (projectionIndex i c) k*(projected i t k-projected i c k))+
      reservoirP (projectionIndex i t)-reservoirP (projectionIndex i c) := by
  simp only [projected_index]
  exact reservoir_finite_support _ _

theorem reservoir_private_row {I : Type*} [DecidableEq I]
    (p : Rates I) (x : State I) (i j : I) (l : Fin 4) :
    (∑ k, reservoirH (projectionIndex i (.inl (j,l))) k*
      (activity x (.inl (j,l))*coefficient p (.inl (j,l)) (projectionSpecies i k))) =
    if j=i then (![ -x.A i,x.B i-p.e i*x.B i,0,p.e i*x.A i^2] : Fin 4 → ℝ) l else 0 := by
  by_cases h : j=i
  · subst j
    fin_cases l <;> norm_num [reservoirH,projectionIndex,activity,coefficient,projectionSpecies,
      Fin.sum_univ_succ] <;> ring
  · fin_cases l <;> norm_num [reservoirH,projectionIndex,activity,coefficient,projectionSpecies,
      Fin.sum_univ_succ,h]

theorem reservoir_shared_row {I : Type*} [DecidableEq I]
    (p : Rates I) (x : State I) (i : I) (l : Fin 4) :
    (∑ k, reservoirH (projectionIndex i (.inr l)) k*
      (activity x (.inr l)*coefficient p (.inr l) (projectionSpecies i k))) =
    (![p.a i+p.b i,p.u*x.z,-(2+p.d)*x.H,p.v*x.z^2] : Fin 4 → ℝ) l := by
  fin_cases l <;> norm_num [reservoirH,projectionIndex,activity,coefficient,projectionSpecies,
    Fin.sum_univ_succ] <;> ring

theorem reservoir_evaluation {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (x : State I) (i : I) (hs : Stationary p x) :
    (∑ c, ∑ k, reservoirH (projectionIndex i c) k*
      (activity x c*coefficient p c (projectionSpecies i k))) =
      2*(x.B i-p.e i*(x.B i-x.A i^2)) := by
  have ha := (hs.1 i).1
  have hb := (hs.1 i).2
  have hh := hs.2.2
  dsimp [fA] at ha
  dsimp [fB] at hb
  dsimp [fH] at hh
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [reservoir_private_row,reservoir_shared_row]
  simp [Fin.sum_univ_succ]
  linear_combination ha+hb+hh

end SharedResourceRealizations
