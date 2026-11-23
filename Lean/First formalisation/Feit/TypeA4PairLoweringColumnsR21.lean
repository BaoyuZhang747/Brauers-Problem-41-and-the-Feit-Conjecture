import Feit.TypeA4PairRootColumnsR21
import Feit.TypeA4PairOppositeRootParametersR21

/-! Actual lowering columns by the constructed root-negation permutation.
The ordinary target is the SAME root reflection, with no independent sign
or opposite-root compatibility premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairLoweringColumnsR21
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneStringsR21 TypeA4PairRootColumnsR21
open TypeA4PairOppositeRootParametersR21

attribute [local instance] rootFintype

theorem negative_eq_iff (r s : Root) : negative r = s ↔ r = negative s := by
  constructor
  · intro h
    simpa only [negative_involutive r] using congrArg negative h
  · intro h
    simpa only [negative_involutive s] using congrArg negative h

variable (k : Type*) [CommRing k]

def negateVector : (Index → k) ≃ₗ[k] (Index → k) :=
  LinearEquiv.funCongrLeft k k indexNegation

theorem negateVector_cartan (j : Fin 8) :
    negateVector k (cartanVector k j) = cartanVector k j := by
  ext (a | r) <;> rfl

theorem negateVector_root (r : Root) :
    negateVector k (rootVector k r) = rootVector k (negative r) := by
  ext (a | s)
  · rfl
  · change (Pi.single (.inr r : Index) (1 : k) : Index → k) (.inr (negative s)) =
      (Pi.single (.inr (negative r) : Index) (1 : k) : Index → k) (.inr s)
    simp only [Pi.single_apply, Sum.inr.injEq, negative_eq_iff]

theorem matrixNegation_mulVec (M : Matrix Index Index k) (v : Index → k) :
    (matrixNegation k M).mulVecLin v =
      negateVector k (M.mulVecLin (negateVector k v)) := by
  change (Matrix.reindex indexNegation indexNegation M).mulVecLin v = _
  rw [Matrix.mulVecLin_reindex]
  rfl

theorem lowering_cartan (i j : Fin 8) :
    (loweringK k i).mulVecLin (cartanVector k j) =
      (|CartanMatrix.E₈ i j| : ℤ) • rootVector k (negative (basisRoot i)) := by
  rw [loweringK, matrixNegation_mulVec, negateVector_cartan, raising_cartan,
    map_zsmul, negateVector_root]

theorem dividedLowering_cartan (i j : Fin 8) :
    (dividedLoweringK k i).mulVecLin (cartanVector k j) = 0 := by
  rw [dividedLoweringK, matrixNegation_mulVec, negateVector_cartan,
    dividedSquare_cartan, map_zero]

theorem lowering_positive (i : Fin 8) :
    (loweringK k i).mulVecLin (rootVector k (basisRoot i)) = cartanVector k i := by
  rw [loweringK, matrixNegation_mulVec, negateVector_root, raising_negative,
    negateVector_cartan]

theorem dividedLowering_positive (i : Fin 8) :
    (dividedLoweringK k i).mulVecLin (rootVector k (basisRoot i)) =
      rootVector k (negative (basisRoot i)) := by
  rw [dividedLoweringK, matrixNegation_mulVec, negateVector_root,
    dividedSquare_negative, negateVector_root]

theorem dividedLowering_root_zero (i : Fin 8) (s : Root) (hs : s ≠ basisRoot i) :
    (dividedLoweringK k i).mulVecLin (rootVector k s) = 0 := by
  have hn : negative s ≠ negative (basisRoot i) := by
    intro h
    exact hs (negative_involutive.injective h)
  rw [dividedLoweringK, matrixNegation_mulVec, negateVector_root,
    dividedSquare_root_zero k i (negative s) hn, map_zero]

theorem lowering_root_zero (i : Fin 8) (s : Root) (hs : s ≠ basisRoot i)
    (hp : pairingHom (basisRoot i).val s.val ≠ 1) :
    (loweringK k i).mulVecLin (rootVector k s) = 0 := by
  have hn : negative s ≠ negative (basisRoot i) := by
    intro h
    exact hs (negative_involutive.injective h)
  have hp' : pairingHom (basisRoot i).val (negative s).val ≠ -1 := by
    rw [negative_val, map_neg]
    omega
  rw [loweringK, matrixNegation_mulVec, negateVector_root,
    raising_root_zero k i (negative s) hn hp', map_zero]

theorem lowering_root_reflection (i : Fin 8) (s : Root)
    (hp : pairingHom (basisRoot i).val s.val = 1) :
    (loweringK k i).mulVecLin (rootVector k s) =
      rootVector k (reflectionPerm (basisRoot i) s) := by
  have hp' : pairingHom (basisRoot i).val (negative s).val = -1 := by
    rw [negative_val, map_neg, hp]
  rw [loweringK, matrixNegation_mulVec, negateVector_root,
    raising_root_add k i (negative s) hp', negateVector_root]
  have he : negative (addRoot (basisRoot i) (negative s) hp') =
      reflectionPerm (basisRoot i) s := by
    apply Subtype.ext
    rw [negative_val, addRoot_val, negative_val]
    change -((basisRoot i).val + -s.val) =
      s.val - pairingHom (basisRoot i).val s.val • (basisRoot i).val
    rw [hp, one_zsmul]
    abel
  exact congrArg (rootVector k) he

theorem lowering_negative (i : Fin 8) :
    (loweringK k i).mulVecLin (rootVector k (negative (basisRoot i))) = 0 := by
  rw [loweringK, matrixNegation_mulVec, negateVector_root, negative_involutive,
    raising_positive, map_zero]

theorem dividedLowering_negative (i : Fin 8) :
    (dividedLoweringK k i).mulVecLin (rootVector k (negative (basisRoot i))) = 0 :=
  dividedLowering_root_zero k i (negative (basisRoot i)) (negative_ne (basisRoot i))

theorem lowering_own_cartan (i : Fin 8) :
    (loweringK k i).mulVecLin (cartanVector k i) =
      (2 : ℤ) • rootVector k (negative (basisRoot i)) := by
  rw [loweringK, matrixNegation_mulVec, negateVector_cartan, raising_own_cartan,
    map_zsmul, negateVector_root]

end Feit.TypeA4PairLoweringColumnsR21
