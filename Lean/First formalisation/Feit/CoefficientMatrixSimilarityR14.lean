import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The literal coefficient action followed by conjugation by an actual matrix
unit, with the convention U * sigma(X) * U.inverse. No fixedness is assumed. -/
namespace Feit.CoefficientMatrixSimilarityR14

variable {L I : Type*} [Field L] [Fintype I] [DecidableEq I]

def similarity (sigma : L ≃+* L) (U : (Matrix I I L)ˣ) :
    Matrix I I L →+* Matrix I I L where
  toFun X := U.val * sigma.toRingHom.mapMatrix X * U.inv
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_one' := by rw [map_one, mul_one, U.val_inv]
  map_add' X Y := by rw [map_add, mul_add, add_mul]
  map_mul' X Y := by
    rw [map_mul]
    calc
      U.val * (sigma.toRingHom.mapMatrix X * sigma.toRingHom.mapMatrix Y) * U.inv =
          U.val * sigma.toRingHom.mapMatrix X * (U.inv * U.val) *
            sigma.toRingHom.mapMatrix Y * U.inv := by
        rw [U.inv_val]
        simp only [mul_one, mul_assoc]
      _ = (U.val * sigma.toRingHom.mapMatrix X * U.inv) *
          (U.val * sigma.toRingHom.mapMatrix Y * U.inv) := by
        simp only [mul_assoc]

theorem similarity_apply (sigma : L ≃+* L) (U : (Matrix I I L)ˣ)
    (X : Matrix I I L) : similarity sigma U X = U.val * X.map sigma * U.inv := rfl

def rationalSimilarity [CharZero L] (sigma : L ≃+* L) (U : (Matrix I I L)ˣ) :
    Matrix I I L →ₐ[ℚ] Matrix I I L := (similarity sigma U).toRatAlgHom

theorem rationalSimilarity_apply [CharZero L] (sigma : L ≃+* L)
    (U : (Matrix I I L)ˣ) (X : Matrix I I L) :
    rationalSimilarity sigma U X = U.val * X.map sigma * U.inv := rfl

end Feit.CoefficientMatrixSimilarityR14
