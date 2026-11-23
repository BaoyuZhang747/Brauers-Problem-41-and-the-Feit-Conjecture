import Feit.WreathTensor
import Feit.FiniteTensorDecomposition
import Feit.CharacterHom
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Actual traces of wreath tensor powers

The trace is computed in the tensor product basis, yielding the product of
the factor traces on the normal base. Irreducibility and the comparison with
the iterated external tensor representation are proved in a separate module.
-/

noncomputable section
namespace Feit.WreathTensor

open scoped BigOperators TensorProduct

variable {K H A I E : Type*} [Field K] [Group H] [Group A] [Fintype I]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Trace of the actual componentwise tensor operator. -/
theorem trace_map (f : I → Module.End K E) :
    LinearMap.trace K (⨂[K] _i : I, E) (PiTensorProduct.map f) =
      ∏ i, LinearMap.trace K E (f i) := by
  classical
  let b := Module.finBasis K E
  let B := Basis.piTensorProduct (fun _ : I => b)
  rw [LinearMap.trace_eq_matrix_trace K B]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, B,
    Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  simp_rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Matrix.diag,
    LinearMap.toMatrix_apply]
  exact (Fintype.prod_sum (fun i j => b.repr (f i (b j)) j)).symm

omit [Fintype I] [FiniteDimensional K E] in
/-- Restriction to the actual base embedding is the componentwise tensor map. -/
theorem representation_base (a : A →* Equiv.Perm I)
    (R : Representation K H E) (g : I → H) :
    representation a R (PermutationWreathProduct.baseEmbedding g) =
      PiTensorProduct.map (fun i => R (g i)) := by
  apply PiTensorProduct.ext
  ext v
  simp [representation_tprod, Equiv.Perm.one_def]
  rw [map_one]
  rfl

/-- The normal-base trace is the product of the actual factor traces. -/
theorem character_base (a : A →* Equiv.Perm I)
    (R : Representation K H E) (g : I → H) :
    (representation a R).character (PermutationWreathProduct.baseEmbedding g) =
      ∏ i, R.character (g i) := by
  change LinearMap.trace K _ _ = _
  rw [representation_base, trace_map]
  rfl

end Feit.WreathTensor
