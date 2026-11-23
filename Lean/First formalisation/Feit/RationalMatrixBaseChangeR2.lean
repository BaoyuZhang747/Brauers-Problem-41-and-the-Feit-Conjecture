import Feit.StandardMatrixProductCornerR2
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Algebra.Algebra.Rat

/-! Scalar extension of an actual rational matrix-product decomposition.
The tensor and matrix equivalences are constructed from the pinned tensor
APIs, with a literal formula for the original rational standard idempotent.
No endomorphism-algebra decomposition is an output assumption.
-/

noncomputable section
namespace Feit.RationalMatrixBaseChangeR2
open TensorProduct StandardMatrixProductCornerR2

variable (K : Type*) [Field K] [CharZero K]

/-- The usual entrywise scalar extension, as a K-algebra equivalence. -/
def matrixScalarEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    K ⊗[ℚ] Matrix n n ℚ ≃ₐ[K] Matrix n n K :=
  { (matrixEquivTensor n ℚ K).symm.toRingEquiv with
    commutes' := by
      intro a
      change (matrixEquivTensor n ℚ K).symm (a ⊗ₜ[ℚ] (1 : Matrix n n ℚ)) = _
      rw [matrixEquivTensor_apply_symm]
      simp [Algebra.algebraMap_eq_smul_one] }

@[simp] theorem matrixScalarEquiv_tmul (n : Type*) [Fintype n] [DecidableEq n]
    (a : K) (M : Matrix n n ℚ) :
    matrixScalarEquiv K n (a ⊗ₜ[ℚ] M) = a • M.map (algebraMap ℚ K) := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- Scalar extension commutes with the actual finite matrix product. -/
def matrixProductScalarEquiv :
    K ⊗[ℚ] MatrixProduct (K := ℚ) n ≃ₐ[K] MatrixProduct (K := K) n :=
  (Algebra.TensorProduct.piRight ℚ K K (fun i => Matrix (n i) (n i) ℚ)).trans
    (AlgEquiv.piCongrRight (fun i => matrixScalarEquiv K (n i)))

@[simp] theorem matrixProductScalarEquiv_tmul (a : K) (x : MatrixProduct (K := ℚ) n)
    (i : ι) :
    matrixProductScalarEquiv K n (a ⊗ₜ[ℚ] x) i =
      a • (x i).map (algebraMap ℚ K) := rfl

theorem matrixProductScalarEquiv_standard (i : ι) (j : n i) :
    matrixProductScalarEquiv K n (1 ⊗ₜ[ℚ] standardIdempotent (K := ℚ) n i j) =
      standardIdempotent (K := K) n i j := by
  funext a
  rw [matrixProductScalarEquiv_tmul, one_smul]
  by_cases h : a = i
  · subst a
    simp [standardIdempotent, diagonalUnit]
  · simp [standardIdempotent, h, Ne.symm h]

variable {A : Type*} [Semiring A] [Algebra ℚ A]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)

/-- The given rational splitting derives, rather than assumes, the splitting
after scalar extension. -/
def splitBaseChange : K ⊗[ℚ] A ≃ₐ[K] MatrixProduct (K := K) n :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eA).trans
    (matrixProductScalarEquiv K n)

@[simp] theorem splitBaseChange_tmul (a : K) (x : A) (i : ι) :
    splitBaseChange K n eA (a ⊗ₜ[ℚ] x) i =
      a • (eA x i).map (algebraMap ℚ K) := rfl

/-- The actual rational element selected by a standard matrix coordinate. -/
def rationalIdempotent (i : ι) (j : n i) : A :=
  eA.symm (standardIdempotent (K := ℚ) n i j)

theorem splitBaseChange_rationalIdempotent (i : ι) (j : n i) :
    splitBaseChange K n eA (1 ⊗ₜ[ℚ] rationalIdempotent n eA i j) =
      standardIdempotent (K := K) n i j := by
  change matrixProductScalarEquiv K n
    (1 ⊗ₜ[ℚ] eA (eA.symm (standardIdempotent (K := ℚ) n i j))) = _
  rw [eA.apply_symm_apply, matrixProductScalarEquiv_standard]

theorem splitBaseChange_symm_standard (i : ι) (j : n i) :
    (splitBaseChange K n eA).symm (standardIdempotent (K := K) n i j) =
      1 ⊗ₜ[ℚ] rationalIdempotent n eA i j := by
  apply (splitBaseChange K n eA).injective
  rw [AlgEquiv.apply_symm_apply, splitBaseChange_rationalIdempotent]

end Feit.RationalMatrixBaseChangeR2
