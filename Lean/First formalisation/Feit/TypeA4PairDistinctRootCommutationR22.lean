import Feit.TypeA4PairMixedRootColumnsR22

/-! The literal distinct-simple positive and opposite parameter groups commute.
All divided-square cross terms are derived directly from actual columns;
there is no cancellation of two and no characteristic restriction. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairDistinctRootCommutationR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneStringsR21 TypeA4PairRootColumnsR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairLoweringColumnsR21
open TypeA4PairSimpleRootGeometryR22 TypeA4PairMixedRootColumnsR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem matrixNegation_twice (M : Matrix Index Index k) :
    matrixNegation k (matrixNegation k M) = M := by
  have hn (a : Index) : indexNegation.symm (indexNegation.symm a) = a := by
    rcases a with i | r
    · rfl
    · change Sum.inr (negative (negative r)) = Sum.inr r
      rw [negative_involutive]
  ext a b
  simp only [matrixNegation_apply, hn]

theorem raising_dividedLowering_zero (i j : Fin 8) (hij : i ≠ j) :
    raisingK k i * dividedLoweringK k j = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rcases a with l | s
  · change (raisingK k i).mulVecLin ((dividedLoweringK k j).mulVecLin (cartanVector k l)) = 0
    rw [dividedLowering_cartan, map_zero]
  · change (raisingK k i).mulVecLin ((dividedLoweringK k j).mulVecLin (rootVector k s)) = 0
    by_cases hs : s = basisRoot j
    · subst s
      have hneg : negative (basisRoot j) ≠ negative (basisRoot i) := by
        intro h
        exact simple_ne j i hij.symm (negative_involutive.injective h)
      have hp := simple_pairing_cases j i hij.symm
      have hn : pairingHom (basisRoot i).val (negative (basisRoot j)).val ≠ -1 := by
        rw [negative_val, map_neg, pairingHom_symmetric]
        omega
      rw [dividedLowering_positive, raising_root_zero k i _ hneg hn]
    · rw [dividedLowering_root_zero k j s hs, map_zero]

theorem dividedLowering_raising_zero (i j : Fin 8) (hij : i ≠ j) :
    dividedLoweringK k j * raisingK k i = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rcases a with l | s
  · change (dividedLoweringK k j).mulVecLin ((raisingK k i).mulVecLin (cartanVector k l)) = 0
    rw [raising_cartan, map_zsmul, dividedLowering_root_zero k j _ (simple_ne i j hij), smul_zero]
  · change (dividedLoweringK k j).mulVecLin ((raisingK k i).mulVecLin (rootVector k s)) = 0
    by_cases hs : s = negative (basisRoot i)
    · subst s
      rw [raising_negative, dividedLowering_cartan]
    · by_cases hp : pairingHom (basisRoot i).val s.val = -1
      · rw [raising_root_reflection k i s hp,
          dividedLowering_root_zero k j _ (raise_target_ne_positive i j hij s hp)]
      · rw [raising_root_zero k i s hs hp, map_zero]

theorem lowering_dividedSquare_zero (i j : Fin 8) (hij : i ≠ j) :
    loweringK k j * dividedSquareK k i = 0 := by
  have h := congrArg (matrixNegation k) (raising_dividedLowering_zero k j i hij.symm)
  simpa only [map_mul, map_zero, dividedLoweringK, loweringK, matrixNegation_twice] using h

theorem dividedSquare_lowering_zero (i j : Fin 8) (hij : i ≠ j) :
    dividedSquareK k i * loweringK k j = 0 := by
  have h := congrArg (matrixNegation k) (dividedLowering_raising_zero k j i hij.symm)
  simpa only [map_mul, map_zero, dividedLoweringK, loweringK, matrixNegation_twice] using h

theorem dividedSquare_dividedLowering_zero (i j : Fin 8) (hij : i ≠ j) :
    dividedSquareK k i * dividedLoweringK k j = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rcases a with l | s
  · change (dividedSquareK k i).mulVecLin ((dividedLoweringK k j).mulVecLin (cartanVector k l)) = 0
    rw [dividedLowering_cartan, map_zero]
  · change (dividedSquareK k i).mulVecLin ((dividedLoweringK k j).mulVecLin (rootVector k s)) = 0
    by_cases hs : s = basisRoot j
    · subst s
      have hn : negative (basisRoot j) ≠ negative (basisRoot i) := by
        intro h
        exact simple_ne j i hij.symm (negative_involutive.injective h)
      rw [dividedLowering_positive, dividedSquare_root_zero k i _ hn]
    · rw [dividedLowering_root_zero k j s hs, map_zero]

theorem dividedLowering_dividedSquare_zero (i j : Fin 8) (hij : i ≠ j) :
    dividedLoweringK k j * dividedSquareK k i = 0 := by
  have h := congrArg (matrixNegation k) (dividedSquare_dividedLowering_zero k j i hij.symm)
  simpa only [map_mul, map_zero, dividedLoweringK, matrixNegation_twice] using h

theorem rootHom_oppositeRootHom_commutation (i j : Fin 8) (hij : i ≠ j) (s t : k) :
    rootHom k i (Multiplicative.ofAdd s) * oppositeRootHom k j (Multiplicative.ofAdd t) =
      oppositeRootHom k j (Multiplicative.ofAdd t) * rootHom k i (Multiplicative.ofAdd s) := by
  apply Units.ext
  change (rootHom k i (Multiplicative.ofAdd s)).val * (oppositeRootHom k j (Multiplicative.ofAdd t)).val =
    (oppositeRootHom k j (Multiplicative.ofAdd t)).val * (rootHom k i (Multiplicative.ofAdd s)).val
  rw [rootHom_val, oppositeRootHom_val]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, raising_dividedLowering_zero k i j hij, dividedLowering_raising_zero k i j hij,
    lowering_dividedSquare_zero k i j hij, dividedSquare_lowering_zero k i j hij,
    dividedSquare_dividedLowering_zero k i j hij, dividedLowering_dividedSquare_zero k i j hij,
    smul_zero, add_zero, zero_add, raising_lowering_commute k i j hij, mul_comm t s]
  abel

end Feit.TypeA4PairDistinctRootCommutationR22
