import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.MatrixAlgebra

/-! The scalar corner of a literal standard diagonal matrix idempotent in
an actual finite product of full matrix algebras. Its compression formula
is calculated from actual matrix entries, not supplied as a corner premise.
-/

noncomputable section
namespace Feit.StandardMatrixProductCornerR2

variable {K : Type*} [Field K]

section Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] (j : n)

def diagonalUnit : Matrix n n K := Matrix.single j j 1

theorem diagonalUnit_idempotent : IsIdempotentElem (diagonalUnit (K := K) j) := by
  change diagonalUnit j * diagonalUnit j = diagonalUnit j
  simp [diagonalUnit]

theorem diagonalUnit_compress (x : Matrix n n K) :
    diagonalUnit j * x * diagonalUnit j = x j j • diagonalUnit j := by
  simp [diagonalUnit, Matrix.single_mul_mul_single, Matrix.smul_single]
end Matrix

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (i : ι) (j : n i)

abbrev MatrixProduct := ∀ a, Matrix (n a) (n a) K

/-- One literal diagonal matrix unit, in one actual product factor. -/
def standardIdempotent : MatrixProduct (K := K) n := Pi.single i (diagonalUnit j)

theorem standardIdempotent_idempotent : IsIdempotentElem (standardIdempotent (K := K) n i j) := by
  change standardIdempotent n i j * standardIdempotent n i j = standardIdempotent n i j
  funext a
  by_cases h : a = i
  · subst a
    simpa only [Pi.mul_apply, standardIdempotent, Pi.single_eq_same] using
      (diagonalUnit_idempotent (K := K) j).eq
  · simp [standardIdempotent, h, Ne.symm h]

theorem standardIdempotent_ne_zero : standardIdempotent (K := K) n i j ≠ 0 := by
  intro h
  have he := congrArg (fun x : MatrixProduct (K := K) n => x i j j) h
  simpa [standardIdempotent, diagonalUnit, Matrix.single] using he

/-- Compression retains just the selected diagonal entry. -/
theorem standardIdempotent_compress (x : MatrixProduct (K := K) n) :
    standardIdempotent n i j * x * standardIdempotent n i j =
      x i j j • standardIdempotent n i j := by
  funext a
  by_cases h : a = i
  · subst a
    simpa only [Pi.mul_apply, Pi.smul_apply, standardIdempotent, Pi.single_eq_same] using
      diagonalUnit_compress j (x i)
  · simp [standardIdempotent, h, Ne.symm h]

/-- The literal corner is scalar, by the calculated compression formula. -/
theorem corner_scalar (c : (standardIdempotent_idempotent (K := K) n i j).Corner) :
    ∃ a : K, c.val = a • standardIdempotent n i j := by
  obtain ⟨x, hx⟩ := c.property
  exact ⟨x i j j, hx.symm.trans (standardIdempotent_compress n i j x)⟩

end Product
end Feit.StandardMatrixProductCornerR2
