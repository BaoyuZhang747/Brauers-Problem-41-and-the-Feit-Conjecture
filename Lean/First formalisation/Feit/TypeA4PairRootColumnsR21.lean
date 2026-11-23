import Feit.TypeA4PairRootParametersR21
import Feit.TypeA4PairRankOneStringsR21
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal raising/divided-square column actions on the SAME Cartan and root
labels. The ordinary root string is derived from the original pairing; the
exceptional opposite-root string retains its integer coefficient two. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootColumnsR21
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneStringsR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def cartanVector (j : Fin 8) : Index → k := Pi.single (.inl j) 1
def rootVector (r : Root) : Index → k := Pi.single (.inr r) 1

theorem raising_cartan (i j : Fin 8) :
    (raisingK k i).mulVecLin (cartanVector k j) =
      (|CartanMatrix.E₈ i j| : ℤ) • rootVector k (basisRoot i) := by
  rw [Matrix.mulVecLin_apply, cartanVector, Matrix.mulVec_single_one]
  ext (a | r) <;>
    simp [Matrix.col_apply, raisingK, matrixMap, raising,
      rootVector, Pi.single_apply, eq_comm, zsmul_eq_mul]

theorem dividedSquare_cartan (i j : Fin 8) :
    (dividedSquareK k i).mulVecLin (cartanVector k j) = 0 := by
  rw [Matrix.mulVecLin_apply, cartanVector, Matrix.mulVec_single_one]
  ext (a | r) <;> simp [Matrix.col_apply, dividedSquareK, matrixMap, dividedSquare]

theorem raising_negative (i : Fin 8) :
    (raisingK k i).mulVecLin (rootVector k (negative (basisRoot i))) =
      cartanVector k i := by
  rw [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one]
  ext (a | r) <;>
    simp [Matrix.col_apply, raisingK, matrixMap, raising,
      cartanVector, Pi.single_apply, eq_comm, no_shift_from_negative]

theorem dividedSquare_negative (i : Fin 8) :
    (dividedSquareK k i).mulVecLin (rootVector k (negative (basisRoot i))) =
      rootVector k (basisRoot i) := by
  rw [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one]
  ext (a | r) <;>
    simp [Matrix.col_apply, dividedSquareK, matrixMap, dividedSquare,
      rootVector, Pi.single_apply, eq_comm]

theorem dividedSquare_root_zero (i : Fin 8) (s : Root)
    (hs : s ≠ negative (basisRoot i)) :
    (dividedSquareK k i).mulVecLin (rootVector k s) = 0 := by
  rw [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one]
  ext (a | r) <;>
    simp [Matrix.col_apply, dividedSquareK, matrixMap, dividedSquare, hs]

theorem raising_root_zero (i : Fin 8) (s : Root)
    (hs : s ≠ negative (basisRoot i)) (hp : pairingHom (basisRoot i).val s.val ≠ -1) :
    (raisingK k i).mulVecLin (rootVector k s) = 0 := by
  rw [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one]
  ext (a | r)
  · simp [Matrix.col_apply, raisingK, matrixMap, raising, hs]
  · have hr : r.val ≠ (basisRoot i).val + s.val := by
      intro h
      exact hp (root_add_pairing (basisRoot i) s r h)
    simp [Matrix.col_apply, raisingK, matrixMap, raising, hr]

theorem raising_root_add (i : Fin 8) (s : Root)
    (hp : pairingHom (basisRoot i).val s.val = -1) :
    (raisingK k i).mulVecLin (rootVector k s) =
      rootVector k (addRoot (basisRoot i) s hp) := by
  have hs : s ≠ negative (basisRoot i) := by
    intro h
    have h' := (pairing_neg_two_iff (basisRoot i) s).mpr h
    omega
  rw [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one]
  ext (a | r)
  · simp [Matrix.col_apply, raisingK, matrixMap, raising, hs,
      rootVector, Pi.single_apply]
  · have he : r.val = (basisRoot i).val + s.val ↔ r = addRoot (basisRoot i) s hp := by
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        exact congrArg Subtype.val h
    simp [Matrix.col_apply, raisingK, matrixMap, raising, he,
      rootVector, Pi.single_apply, eq_comm]

theorem raising_positive (i : Fin 8) :
    (raisingK k i).mulVecLin (rootVector k (basisRoot i)) = 0 := by
  apply raising_root_zero k i (basisRoot i) (negative_ne (basisRoot i)).symm
  rw [root_pairing_self]
  norm_num

theorem dividedSquare_positive (i : Fin 8) :
    (dividedSquareK k i).mulVecLin (rootVector k (basisRoot i)) = 0 :=
  dividedSquare_root_zero k i (basisRoot i) (negative_ne (basisRoot i)).symm

theorem raising_own_cartan (i : Fin 8) :
    (raisingK k i).mulVecLin (cartanVector k i) =
      (2 : ℤ) • rootVector k (basisRoot i) := by
  rw [raising_cartan]
  congr 1
  fin_cases i <;> decide

end Feit.TypeA4PairRootColumnsR21
