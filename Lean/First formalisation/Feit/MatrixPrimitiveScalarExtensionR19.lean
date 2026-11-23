import Feit.MatrixComponentScalarExtensionR19

/-! The specified primitive matrix idempotent retains both its factor and
diagonal index under the actual matrix scalar extension. -/
noncomputable section
open scoped TensorProduct
namespace Feit.MatrixPrimitiveScalarExtensionR19
open StandardMatrixProductCornerR2 MatrixComponentScalarExtensionR19

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

theorem matrixProductEquiv_standardIdempotent (i : ι) (j : n i) :
    matrixProductEquiv K L n (1 ⊗ₜ[K] standardIdempotent (K := K) n i j) =
      standardIdempotent (K := L) n i j := by
  funext a
  rw [matrixProductEquiv_tmul, one_smul]
  by_cases ha : a = i
  · subst a
    simp [standardIdempotent, diagonalUnit]
  · simp [standardIdempotent, ha, Ne.symm ha]

variable {A B : Type*} [Semiring A] [Algebra K A]
  [Semiring B] [Algebra L B]
  (φ : MatrixProduct (K := K) n ≃ₐ[K] A)
  (comparison : L ⊗[K] A ≃ₐ[L] B)

theorem matrixDecomposition_standardIdempotent (i : ι) (j : n i) :
    matrixDecomposition K L n φ comparison
        (standardIdempotent (K := L) n i j) =
      comparison (1 ⊗ₜ[K] φ (standardIdempotent (K := K) n i j)) := by
  have hs : (matrixProductEquiv K L n).symm
      (standardIdempotent (K := L) n i j) =
        1 ⊗ₜ[K] standardIdempotent (K := K) n i j := by
    apply (matrixProductEquiv K L n).injective
    rw [AlgEquiv.apply_symm_apply, matrixProductEquiv_standardIdempotent]
  change comparison ((Algebra.TensorProduct.congr
      (AlgEquiv.refl : L ≃ₐ[L] L) φ)
    ((matrixProductEquiv K L n).symm
      (standardIdempotent (K := L) n i j))) = _
  rw [hs]
  rfl

end Feit.MatrixPrimitiveScalarExtensionR19
