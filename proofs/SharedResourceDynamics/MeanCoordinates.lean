module
public import proofs.SharedResourceRealizations.Source

@[expose] public section

namespace SharedResourceDynamics

/-! An invertible average/deviation transformation. The zero-sum spaces are
actual subspaces; no independence of redundant deviations is assumed. -/

def zeroSumSpace (I : Type*) [Fintype I] : Submodule ℝ (I → ℝ) where
  carrier := {v | ∑ i, v i=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ i,x i)=0 at hx
    change (∑ i,y i)=0 at hy
    change (∑ i,(x+y) i)=0
    simp only [Pi.add_apply,Finset.sum_add_distrib,hx,hy,add_zero]
  smul_mem' := by
    intro c x hx
    change (∑ i,x i)=0 at hx
    change (∑ i,(c • x) i)=0
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hx,mul_zero]

/-- A constrained function is evaluated by its underlying function. -/
instance {I : Type*} [Fintype I] : CoeFun (zeroSumSpace I) (fun _ => I → ℝ) where
  coe v := v.1

abbrev RawVector (I : Type*) := (I → ℝ) × ((I → ℝ) × (ℝ × ℝ))
abbrev BlockVector (I : Type*) [Fintype I] :=
  (ℝ × (ℝ × (ℝ × ℝ))) × (zeroSumSpace I × zeroSumSpace I)

noncomputable def moduleMean {I : Type*} [Fintype I] (v : I → ℝ) : ℝ :=
  (∑ i,v i)/(Fintype.card I:ℝ)

theorem card_real_ne_zero (I : Type*) [Fintype I] [Nonempty I] :
    (Fintype.card I:ℝ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem sum_centered {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) :
    (∑ i,(v i-moduleMean v))=0 := by
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    moduleMean]
  field_simp [card_real_ne_zero I]
  ring

noncomputable def scaledAverage {I : Type*} [Fintype I] [Nonempty I]
    (B : ℝ) (h : RawVector I) : BlockVector I :=
  ⟨⟨moduleMean (fun i => h.1 i/B),moduleMean (fun i => h.2.1 i/B),h.2.2⟩,
    ⟨⟨fun i => h.1 i/B-moduleMean (fun i => h.1 i/B),sum_centered _⟩,
      ⟨fun i => h.2.1 i/B-moduleMean (fun i => h.2.1 i/B),sum_centered _⟩⟩⟩

noncomputable def reconstructAverage {I : Type*} [Fintype I]
    (B : ℝ) (h : BlockVector I) : RawVector I :=
  ⟨fun i => B*(h.1.1+h.2.1 i),fun i => B*(h.1.2.1+h.2.2 i),h.1.2.2⟩

theorem reconstruct_scaledAverage {I : Type*} [Fintype I] [Nonempty I]
    (B : ℝ) (hB : B ≠ 0) (h : RawVector I) :
    reconstructAverage B (scaledAverage B h)=h := by
  apply Prod.ext
  · funext i
    dsimp [reconstructAverage,scaledAverage]
    field_simp
    ring
  · apply Prod.ext
    · funext i
      dsimp [reconstructAverage,scaledAverage]
      field_simp
      ring
    · rfl

theorem mean_const_add_zeroSum {I : Type*} [Fintype I] [Nonempty I]
    (m : ℝ) (v : zeroSumSpace I) : moduleMean (fun i => m+v i)=m := by
  have hv : (∑ i,v i)=0 := v.property
  simp only [moduleMean,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hv,add_zero]
  field_simp [card_real_ne_zero I]

theorem scaledAverage_reconstruct {I : Type*} [Fintype I] [Nonempty I]
    (B : ℝ) (hB : B ≠ 0) (h : BlockVector I) :
    scaledAverage B (reconstructAverage B h)=h := by
  have hA : (fun i => (reconstructAverage B h).1 i/B)=
      (fun i => h.1.1+h.2.1 i) := by
    funext i
    dsimp [reconstructAverage]
    field_simp
  have hB' : (fun i => (reconstructAverage B h).2.1 i/B)=
      (fun i => h.1.2.1+h.2.2 i) := by
    funext i
    dsimp [reconstructAverage]
    field_simp
  apply Prod.ext
  · apply Prod.ext
    · change moduleMean (fun i => (reconstructAverage B h).1 i/B)=h.1.1
      rw [hA,mean_const_add_zeroSum]
    · apply Prod.ext
      · change moduleMean (fun i => (reconstructAverage B h).2.1 i/B)=h.1.2.1
        rw [hB',mean_const_add_zeroSum]
      · rfl
  · apply Prod.ext <;> apply Subtype.ext <;> funext i
    · change ((reconstructAverage B h).1 i/B)-
        moduleMean (fun j => (reconstructAverage B h).1 j/B)=h.2.1 i
      rw [congrFun hA i,hA,mean_const_add_zeroSum]
      ring
    · change ((reconstructAverage B h).2.1 i/B)-
        moduleMean (fun j => (reconstructAverage B h).2.1 j/B)=h.2.2 i
      rw [congrFun hB' i,hB',mean_const_add_zeroSum]
      ring

/-- The full dimension is preserved, including a one-module family. -/
noncomputable def averageEquiv {I : Type*} [Fintype I] [Nonempty I]
    (B : ℝ) (hB : B ≠ 0) : RawVector I ≃ BlockVector I where
  toFun := scaledAverage B
  invFun := reconstructAverage B
  left_inv := reconstruct_scaledAverage B hB
  right_inv := scaledAverage_reconstruct B hB

end SharedResourceDynamics
