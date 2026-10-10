module
public import proofs.SharedResourceDynamics.TransportedClassicalPermanence

@[expose] public section

namespace SharedResourceDynamics
open SharedResourceRealizations

noncomputable def transportLinearMap {I : Type*} [Fintype I] [DecidableEq I]
    (sa sb : I → I → ℝ) : (Species I → ℝ) →ₗ[ℝ] (Species I → ℝ) where
  toFun x s :=
    (∑ ij : I × I,sa ij.1 ij.2*x (.inl (ij.1,0))*
      (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s))+
    (∑ ij : I × I,sb ij.1 ij.2*x (.inl (ij.1,1))*
      (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s))
  map_add' x y := by
    funext s
    simp [mul_add,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext s
    change
      (∑ ij : I × I,sa ij.1 ij.2*(r*x (.inl (ij.1,0)))*
        (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s))+
      (∑ ij : I × I,sb ij.1 ij.2*(r*x (.inl (ij.1,1)))*
        (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s))=
      r*((∑ ij : I × I,sa ij.1 ij.2*x (.inl (ij.1,0))*
        (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s))+
      (∑ ij : I × I,sb ij.1 ij.2*x (.inl (ij.1,1))*
        (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s)))
    rw [mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro ij _ <;> ring

noncomputable def transportCLM {I : Type*} [Fintype I] [DecidableEq I]
    (sa sb : I → I → ℝ) : (Species I → ℝ) →L[ℝ] (Species I → ℝ) :=
  LinearMap.toContinuousLinearMap (transportLinearMap sa sb)

noncomputable def transportedJacobianCLM {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : Species I → ℝ) :
    (Species I → ℝ) →L[ℝ] (Species I → ℝ) := jacobianCLM p x+transportCLM sa sb

theorem transported_coordinate_linear {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : Species I → ℝ) :
    transportedCoordinateField p sa sb x=coordinateField p x+transportCLM sa sb x := by
  funext s
  change
    (sourceDerivative p (fromCoordinates x) s+
      (∑ ij : I × I,sa ij.1 ij.2*x (.inl (ij.1,0))*
        (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s)))+
      (∑ ij : I × I,sb ij.1 ij.2*x (.inl (ij.1,1))*
        (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s))=
    sourceDerivative p (fromCoordinates x) s+
      ((∑ ij : I × I,sa ij.1 ij.2*x (.inl (ij.1,0))*
        (complexes (.inl (ij.2,0)) s-complexes (.inl (ij.1,0)) s))+
      (∑ ij : I × I,sb ij.1 ij.2*x (.inl (ij.1,1))*
        (complexes (.inl (ij.2,1)) s-complexes (.inl (ij.1,1)) s)))
  ring

/-- Directed transport contributes only a linear term. The exact nonlinear
remainder is the one already bounded for the untransported polynomial field. -/
theorem transported_vector_taylor {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x h : Species I → ℝ) :
    transportedCoordinateField p sa sb (x+h)=transportedCoordinateField p sa sb x+
      transportedJacobianCLM p sa sb x h+remainderVector p h := by
  rw [transported_coordinate_linear,transported_coordinate_linear,field_vector_taylor,map_add]
  simp only [transportedJacobianCLM,add_apply]
  abel

theorem hasFDerivAt_transported_field {I : Type*} [Fintype I] [DecidableEq I]
    (p : Rates I) (sa sb : I → I → ℝ) (x : Species I → ℝ) :
    HasFDerivAt (transportedCoordinateField p sa sb) (transportedJacobianCLM p sa sb x) x := by
  rw [show transportedCoordinateField p sa sb=
    (fun y => coordinateField p y+transportCLM sa sb y) from
      funext (transported_coordinate_linear p sa sb)]
  exact (hasFDerivAt_original_field p x).add (transportCLM sa sb).hasFDerivAt

end SharedResourceDynamics
