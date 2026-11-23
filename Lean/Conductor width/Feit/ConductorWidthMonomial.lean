import Feit.WreathProduct
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Actual ordinary monomial representations

This is the matrix action used in conductor-width Proposition 4.5, on the
ordinary coordinate space (not a tensor power). The ambient group is a
finite permutation wreath product when its coefficient and permutation
groups are finite. Its trace is computed from its actual linear maps.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

variable {K H A I : Type*} [Field K] [Group H] [Group A]
  (a : A →* Equiv.Perm I) (c : H →* Kˣ)

def operator (x : PermutationWreathProduct H a) : Module.End K (I → K) where
  toFun v i := (c (x.left ((a x.right).symm i)) : K) * v ((a x.right).symm i)
  map_add' v w := by ext i; simp [mul_add]
  map_smul' r v := by ext i; simp [mul_left_comm]

def representation : Representation K (PermutationWreathProduct H a) (I → K) where
  toFun := operator a c
  map_one' := by
    ext v i
    simp [operator, Equiv.Perm.one_def]
  map_mul' x y := by
    ext v i
    simp [operator, PermutationWreathProduct.mul_left,
      PermutationWreathProduct.mul_right, map_mul, Equiv.Perm.mul_def,
      Module.End.mul_apply, mul_assoc]

@[simp] theorem representation_apply (x : PermutationWreathProduct H a) (v : I → K) (i : I) :
    representation a c x v i =
      (c (x.left ((a x.right).symm i)) : K) * v ((a x.right).symm i) := rfl

@[simp] theorem representation_base (f : I → H) (v : I → K) (i : I) :
    representation a c (PermutationWreathProduct.baseEmbedding f) v i =
      (c (f i) : K) * v i := by
  simp [representation_apply, Equiv.Perm.one_def]

@[simp] theorem representation_permutation (g : A) (v : I → K) (i : I) :
    representation a c (PermutationWreathProduct.permutationEmbedding g) v i =
      v ((a g).symm i) := by simp

theorem representation_permutation_single [DecidableEq I] (g : A) (i : I) :
    representation a c (PermutationWreathProduct.permutationEmbedding g) (Pi.single i 1) =
      Pi.single (a g i) 1 := by
  ext j
  simp only [representation_permutation, Pi.single_apply]
  by_cases h : j = a g i
  · subst j; simp
  · have h' : (a g).symm j ≠ i := fun e => h (by simpa using congrArg (a g) e)
    simp [h, h', Ne.symm h, Ne.symm h']

theorem character_eq [Fintype I] [DecidableEq I] (x : PermutationWreathProduct H a) :
    (representation a c).character x =
      ∑ i : I, if (a x.right).symm i = i then (c (x.left i) : K) else 0 := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K I)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, representation_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (a x.right).symm i = i
  · simp [hi]
  · simp [Pi.single_apply, hi, Ne.symm hi]

theorem character_base [Fintype I] (f : I → H) :
    (representation a c).character (PermutationWreathProduct.baseEmbedding f) =
      ∑ i : I, (c (f i) : K) := by
  classical
  simp [character_eq, Equiv.Perm.one_def]

theorem character_eq_zero_of_no_fixed_point [Fintype I]
    (x : PermutationWreathProduct H a) (hx : ∀ i : I, a x.right i ≠ i) :
    (representation a c).character x = 0 := by
  classical
  rw [character_eq]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (a x.right).symm i ≠ i := by
    intro h
    apply hx i
    simpa using (congrArg (a x.right) h).symm
  simp [hi]

/-- Distinct coefficient and place data give distinct actual linear maps. -/
theorem representation_injective (ha : Function.Injective a) (hc : Function.Injective c) :
    Function.Injective (representation a c) := by
  classical
  intro x y hxy
  have hp (i : I) : a x.right i = a y.right i := by
    have hs : (a y.right).symm (a x.right i) = i := by
      by_contra hs
      have hv := congrArg (fun f : Module.End K (I → K) => f (Pi.single i 1) (a x.right i)) hxy
      have hz : (c (x.left i) : K) = 0 := by
        simpa [representation_apply, Pi.single_apply, hs, Ne.symm hs] using hv
      exact Units.ne_zero _ hz
    simpa using congrArg (a y.right) hs
  have hr : x.right = y.right := ha (by ext i; exact hp i)
  apply PermutationWreathProduct.ext
  · funext i
    apply hc
    apply Units.val_injective
    have hv := congrArg (fun f : Module.End K (I → K) => f (fun _ => 1) (a x.right i)) hxy
    simpa [representation_apply, ← hr] using hv
  · exact hr

/-- Left multiplication on a group, as the literal place permutation. -/
def regularAction (A : Type*) [Group A] : A →* Equiv.Perm A where
  toFun := Equiv.mulLeft
  map_one' := by ext i; simp
  map_mul' b d := by ext i; simp [mul_assoc]

@[simp] theorem regularAction_apply (b i : A) : regularAction A b i = b * i := rfl

@[simp] theorem regularAction_symm_apply (b i : A) :
    (regularAction A b).symm i = b⁻¹ * i := rfl

theorem regular_character_eq_zero [Fintype A]
    (x : PermutationWreathProduct H (regularAction A)) (hx : x.right ≠ 1) :
    (representation (regularAction A) c).character x = 0 := by
  apply character_eq_zero_of_no_fixed_point
  intro i hi
  apply hx
  exact mul_right_cancel (show x.right * i = 1 * i by simpa using hi)

end Feit.ConductorWidth.Monomial
