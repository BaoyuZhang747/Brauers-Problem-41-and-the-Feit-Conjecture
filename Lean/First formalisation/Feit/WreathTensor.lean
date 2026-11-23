import Feit.WreathProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining

/-!
# Actual tensor-power representations of permutation wreath products

For the right-action wreath convention inherited from the B/C formalisation,
the operator is a componentwise tensor map followed by place permutation.
The group law is proved on pure tensors. Uniform intertwiners act in every
tensor position and commute with every place permutation, as used in
round-08 `red:components`.
-/

noncomputable section
namespace Feit.WreathTensor

open scoped TensorProduct

variable {K H A I E F : Type*} [Field K] [Group H] [Group A]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  (a : A →* Equiv.Perm I) (R : Representation K H E)

/-- Component operators are applied before the place permutation. -/
def operator (x : PermutationWreathProduct H a) :
    Module.End K (⨂[K] _i : I, E) :=
  (PiTensorProduct.reindex K (fun _ : I => E) (a x.right)).toLinearMap.comp
    (PiTensorProduct.map (fun i => R (x.left i)))

@[simp]
theorem operator_tprod (x : PermutationWreathProduct H a) (v : I → E) :
    operator a R x (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (fun i =>
        R (x.left ((a x.right).symm i)) (v ((a x.right).symm i))) := by
  simp [operator]

/-- The ordinary wreath tensor representation, with multiplication checked
on the actual tensor space. No extension character is assumed. -/
def representation : Representation K (PermutationWreathProduct H a) (⨂[K] i : I, E) where
  toFun := operator a R
  map_one' := by
    apply PiTensorProduct.ext
    ext v
    simp [operator, Equiv.Perm.one_def]
  map_mul' x y := by
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, operator_tprod]
    apply congrArg (PiTensorProduct.tprod K)
    funext i
    simp [PermutationWreathProduct.mul_left, PermutationWreathProduct.mul_right,
      map_mul, Equiv.Perm.mul_def, Module.End.mul_apply]
    rw [map_mul]
    rfl

@[simp]
theorem representation_tprod (x : PermutationWreathProduct H a) (v : I → E) :
    representation a R x (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (fun i =>
        R (x.left ((a x.right).symm i)) (v ((a x.right).symm i))) :=
  operator_tprod a R x v

variable {R} {S : Representation K H F}

/-- Apply one genuine intertwiner in every tensor position. -/
def uniformIntertwiner (f : Representation.IntertwiningMap R S) :
    Representation.IntertwiningMap (representation a R) (representation a S) where
  toLinearMap := PiTensorProduct.map (fun _ : I => f.toLinearMap)
  isIntertwining' x := by
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      representation_tprod, PiTensorProduct.map_tprod]
    apply congrArg (PiTensorProduct.tprod K)
    funext i
    exact Representation.IntertwiningMap.isIntertwining R S f
      (x.left ((a x.right).symm i)) (v ((a x.right).symm i))

@[simp]
theorem uniformIntertwiner_tprod (f : Representation.IntertwiningMap R S) (v : I → E) :
    uniformIntertwiner a f (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (fun i => f (v i)) := PiTensorProduct.map_tprod _ _

/-- The same intertwining equivalence extends over the whole wreath group,
including all place permutations. -/
def uniformEquiv (e : Representation.Equiv R S) :
    Representation.Equiv (representation a R) (representation a S) where
  toLinearEquiv := PiTensorProduct.congr (fun _ : I => e.toLinearEquiv)
  isIntertwining' := (uniformIntertwiner a e.toIntertwiningMap).isIntertwining'

end Feit.WreathTensor
