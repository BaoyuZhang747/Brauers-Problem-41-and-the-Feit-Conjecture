import Feit.TypeA4PairCartanBracketR22
import Feit.TypeA4PairDistinctRootCommutationR22

/-! Actual Cartan commutator relations on the original matrix carrier.
The original integer Gram entries govern both raising and lowering, and
the constructed Cartan matrices commute. No Lie presentation is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCartanRelationsR22
open TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21 TypeA4PairRankOneStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairLoweringColumnsR21 TypeA4PairMixedRootColumnsR22
open TypeA4PairDistinctRootCommutationR22 TypeA4PairCartanBracketR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem cartan_raising_cartan (i j l : Fin 8) :
    (cartanBracket k i).mulVecLin ((raisingK k j).mulVecLin (cartanVector k l)) -
        (raisingK k j).mulVecLin ((cartanBracket k i).mulVecLin (cartanVector k l)) =
      CartanMatrix.E₈ i j • (raisingK k j).mulVecLin (cartanVector k l) := by
  rw [raising_cartan, map_zsmul, cartanBracket_root, cartanBracket_cartan, map_zero, sub_zero]
  have hp : pairingHom (basisRoot i).val (basisRoot j).val = CartanMatrix.E₈ i j :=
    pairingHom_basis i j
  rw [hp]
  exact smul_comm _ _ _

theorem cartan_raising_root (i j : Fin 8) (s : Root) :
    (cartanBracket k i).mulVecLin ((raisingK k j).mulVecLin (rootVector k s)) -
        (raisingK k j).mulVecLin ((cartanBracket k i).mulVecLin (rootVector k s)) =
      CartanMatrix.E₈ i j • (raisingK k j).mulVecLin (rootVector k s) := by
  have hp : pairingHom (basisRoot i).val (basisRoot j).val = CartanMatrix.E₈ i j :=
    pairingHom_basis i j
  by_cases hs : s = negative (basisRoot j)
  · subst s
    rw [raising_negative, cartanBracket_cartan, cartanBracket_root, map_zsmul,
      raising_negative, zero_sub, negative_val, map_neg, hp]
    simp only [neg_smul, neg_neg]
  · by_cases hj : pairingHom (basisRoot j).val s.val = -1
    · rw [raising_root_add k j s hj, cartanBracket_root, cartanBracket_root,
        map_zsmul, raising_root_add k j s hj, addRoot_val, map_add, hp, add_zsmul]
      abel
    · simp only [raising_root_zero k j s hs hj, map_zero, cartanBracket_root,
        map_zsmul, smul_zero, sub_self]

theorem cartanBracket_raising (i j : Fin 8) :
    cartanBracket k i * raisingK k j - raisingK k j * cartanBracket k i =
      CartanMatrix.E₈ i j • raisingK k j := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  rcases a with l | s
  · exact cartan_raising_cartan k i j l
  · exact cartan_raising_root k i j s

theorem matrixNegation_cartanBracket (i : Fin 8) :
    matrixNegation k (cartanBracket k i) = -(cartanBracket k i) := by
  simp only [cartanBracket, map_sub, map_mul, loweringK, matrixNegation_twice]
  abel

theorem cartanBracket_lowering (i j : Fin 8) :
    cartanBracket k i * loweringK k j - loweringK k j * cartanBracket k i =
      (-CartanMatrix.E₈ i j) • loweringK k j := by
  have h := congrArg (matrixNegation k) (cartanBracket_raising k i j)
  have h' : -(cartanBracket k i * loweringK k j) + loweringK k j * cartanBracket k i =
      CartanMatrix.E₈ i j • loweringK k j := by
    simpa only [map_sub, map_mul, map_zsmul, matrixNegation_cartanBracket,
      neg_mul, mul_neg, sub_neg_eq_add, loweringK] using h
  calc
    cartanBracket k i * loweringK k j - loweringK k j * cartanBracket k i =
        -(-(cartanBracket k i * loweringK k j) + loweringK k j * cartanBracket k i) := by abel
    _ = -(CartanMatrix.E₈ i j • loweringK k j) := congrArg Neg.neg h'
    _ = (-CartanMatrix.E₈ i j) • loweringK k j := (neg_smul _ _).symm

theorem cartanBracket_commute (i j : Fin 8) :
    cartanBracket k i * cartanBracket k j = cartanBracket k j * cartanBracket k i := by
  rw [cartanBracket_eq_diagonal, cartanBracket_eq_diagonal]
  exact (Matrix.commute_diagonal _ _).eq

end Feit.TypeA4PairCartanRelationsR22
