import Feit.WreathTensor
import Feit.ScalarExtensionHom
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Literal coordinate matrices of the wreath tensor representation

The tensor basis is indexed by functions from the set of places to the
component basis index. Its operator entries are finite products with the
actual place permutation. Every coefficient-field homomorphism therefore
commutes with the entire wreath operator, not merely the normal base.
-/

noncomputable section
open scoped TensorProduct BigOperators
open Module

namespace Feit.WreathTensor

variable {K L H A I κ : Type*} [Field K] [Field L] [Group H] [Group A]
  [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

/-- The genuine tensor-product basis, indexed by one basis choice per place. -/
def coordinateBasis : Basis (I → κ) K (⨂[K] _i : I, (κ → K)) :=
  Basis.piTensorProduct (fun _ : I => Pi.basisFun K κ)

omit [DecidableEq I] in
@[simp] theorem coordinateBasis_apply (p : I → κ) :
    coordinateBasis (K := K) p = PiTensorProduct.tprod K (fun i => Pi.single (p i) 1) := by
  simp [coordinateBasis, Pi.basisFun_apply]

omit [DecidableEq I] [DecidableEq κ] in
@[simp] theorem coordinateBasis_repr_tprod (v : I → κ → K) (p : I → κ) :
    (coordinateBasis (K := K)).repr (PiTensorProduct.tprod K v) p = ∏ i, v i (p i) := by
  simp [coordinateBasis]

variable (a : A →* Equiv.Perm I) (R : Representation K H (κ → K))

/-- Matrices of the actual wreath tensor action in its tensor basis. -/
def matrixRepresentation : PermutationWreathProduct H a →* Matrix (I → κ) (I → κ) K :=
  (LinearMap.toMatrixAlgEquiv coordinateBasis).toMonoidHom.comp (representation a R)

/-- The full wreath operator has an explicit place-permuted product formula. -/
theorem matrixRepresentation_apply (x : PermutationWreathProduct H a) (r c : I → κ) :
    matrixRepresentation a R x r c = ∏ i,
      LinearMap.toMatrix' (R (x.left ((a x.right).symm i)))
        (r i) (c ((a x.right).symm i)) := by
  change LinearMap.toMatrixAlgEquiv coordinateBasis (representation a R x) r c = _
  rw [LinearMap.toMatrixAlgEquiv_apply, coordinateBasis_apply, representation_tprod,
    coordinateBasis_repr_tprod]
  rfl

/-- The same formula with products indexed by original tensor positions. -/
theorem matrixRepresentation_apply_original (x : PermutationWreathProduct H a)
    (r c : I → κ) :
    matrixRepresentation a R x r c = ∏ i,
      LinearMap.toMatrix' (R (x.left i)) (r (a x.right i)) (c i) := by
  rw [matrixRepresentation_apply]
  simpa only [Equiv.apply_symm_apply] using
    (Equiv.prod_comp (a x.right).symm (fun i =>
      LinearMap.toMatrix' (R (x.left i)) (r (a x.right i)) (c i)))

/-- Invertible matrices come from the actual group representation. -/
def matrixUnits : PermutationWreathProduct H a →* (Matrix (I → κ) (I → κ) K)ˣ :=
  (matrixRepresentation a R).toHomUnits

@[simp] theorem matrixUnits_val (x : PermutationWreathProduct H a) :
    (matrixUnits a R x : Matrix (I → κ) (I → κ) K) = matrixRepresentation a R x := rfl

/-- The ordinary wreath action in literal tensor-basis coordinates. -/
def coordinateRepresentation : Representation K (PermutationWreathProduct H a) ((I → κ) → K) :=
  ((coordinateBasis (K := K) (I := I) (κ := κ)).equivFun.conjAlgEquiv K).toMonoidHom.comp
    (representation a R)

/-- The tensor basis gives an exact representation equivalence. -/
def coordinateRepresentationEquiv :
    Representation.Equiv (representation a R) (coordinateRepresentation a R) :=
  .mk coordinateBasis.equivFun (fun g => by
    apply LinearMap.ext
    intro t
    change coordinateBasis.equivFun (representation a R g t) =
      coordinateBasis.equivFun (representation a R g
        (coordinateBasis.equivFun.symm (coordinateBasis.equivFun t)))
    rw [LinearEquiv.symm_apply_apply])

@[simp] theorem toMatrix_coordinateRepresentation (x : PermutationWreathProduct H a) :
    LinearMap.toMatrix' (coordinateRepresentation a R x) = matrixRepresentation a R x := rfl

/-- Applying a coefficient-field homomorphism to the entire wreath matrix
equals the tensor matrix of the coefficient-mapped original representation. -/
theorem matrixRepresentation_map (σ : K →+* L) (x : PermutationWreathProduct H a) :
    (matrixRepresentation a R x).map σ =
      matrixRepresentation a (coordinateScalarExtension σ R) x := by
  ext r c
  simp only [Matrix.map_apply, matrixRepresentation_apply, map_prod,
    toMatrix_coordinateScalarExtension]

/-- The corresponding coordinate representations agree literally after
coefficient mapping, including all elements with nontrivial permutation part. -/
theorem coordinateRepresentation_scalarExtension (σ : K →+* L) :
    coordinateScalarExtension σ (coordinateRepresentation a R) =
      coordinateRepresentation a (coordinateScalarExtension σ R) := by
  apply MonoidHom.ext
  intro x
  apply LinearMap.toMatrix'.injective
  rw [toMatrix_coordinateScalarExtension, toMatrix_coordinateRepresentation,
    toMatrix_coordinateRepresentation, matrixRepresentation_map]

end Feit.WreathTensor
