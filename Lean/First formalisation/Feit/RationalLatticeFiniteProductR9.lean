import Feit.RationalLatticeOperatorsR8
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! The literal rational extension of a finite product of integral lattices.
The equivalence is constructed from coordinate evaluation and finite sums
of coordinate insertions, with no finite-rank or geometric premise. -/
noncomputable section
open scoped TensorProduct BigOperators Classical
namespace Feit.RationalLatticeFiniteProductR9
open RationalLatticeOperatorsR8
variable (I X : Type*) [Fintype I] [DecidableEq I] [AddCommGroup X]

def coordinate (i : I) : (I → X) →+ X where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

def insertion (i : I) : X →+ (I → X) where
  toFun x := Pi.single i x
  map_zero' := by ext j; simp [Pi.single_apply]
  map_add' x y := by ext j; by_cases h : i=j <;> simp [Pi.single_apply,h]

def forward : RationalSpace (I → X) →ₗ[ℚ] (I → RationalSpace X) where
  toFun z i := extension (I → X) X (coordinate I X i) z
  map_add' x y := by ext i; exact map_add _ x y
  map_smul' q z := by ext i; exact map_smul _ q z

def backward : (I → RationalSpace X) →ₗ[ℚ] RationalSpace (I → X) where
  toFun z := ∑ i, extension X (I → X) (insertion I X i) (z i)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' q z := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

@[simp] theorem forward_tmul (q : ℚ) (x : I → X) (i : I) :
    forward I X (q ⊗ₜ[ℤ] x) i = q ⊗ₜ[ℤ] (x i) := rfl

theorem insertion_sum (x : I → X) : ∑ i, insertion I X i (x i) = x := by
  ext j
  simp [insertion,Pi.single_apply]

theorem backward_tmul (q : ℚ) (x : I → X) :
    backward I X (fun i => q ⊗ₜ[ℤ] (x i)) = q ⊗ₜ[ℤ] x := by
  change (∑ i, extension X (I → X) (insertion I X i) (q ⊗ₜ[ℤ] (x i))) = _
  simp only [extension_tmul]
  rw [←TensorProduct.tmul_sum, insertion_sum]

theorem forward_insertion (i : I) (z : RationalSpace X) :
    forward I X (extension X (I → X) (insertion I X i) z) = Pi.single i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul q x =>
    ext j
    by_cases h : i=j <;> simp [extension_tmul,forward_tmul,insertion,Pi.single_apply,h]
  | add z w hz hw =>
    rw [map_add,map_add,hz,hw]
    ext j
    by_cases h : i=j <;> simp [Pi.single_apply,h]

theorem backward_forward (z : RationalSpace (I → X)) :
    backward I X (forward I X z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul q x => exact backward_tmul I X q x
  | add z w hz hw => simp only [map_add,hz,hw]

theorem forward_backward (z : I → RationalSpace X) :
    forward I X (backward I X z) = z := by
  change forward I X (∑ i, extension X (I → X) (insertion I X i) (z i)) = z
  rw [map_sum]
  simp only [forward_insertion]
  ext j
  simp [Pi.single_apply]

def equivalence : RationalSpace (I → X) ≃ₗ[ℚ] (I → RationalSpace X) :=
  { forward I X with
    invFun := backward I X
    left_inv := backward_forward I X
    right_inv := forward_backward I X }

@[simp] theorem equivalence_integral (x : I → X) (i : I) :
    equivalence I X (integral (I → X) x) i = integral X (x i) := rfl

end Feit.RationalLatticeFiniteProductR9
