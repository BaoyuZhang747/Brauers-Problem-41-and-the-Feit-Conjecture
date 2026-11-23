import Feit.TypeA4PairOrthogonalRootCommutationR22

/-! The SAME orthogonal simple root-parameter groups commute. Every divided
cross term is proved zero on the original columns, without cancellation of
two or a group-presentation assumption. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOrthogonalRootParametersR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairMixedRootColumnsR22 TypeA4PairOrthogonalRootCommutationR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem orthogonal_raising_dividedSquare_zero (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    raisingK k i * dividedSquareK k j = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rcases a with l | s
  · change (raisingK k i).mulVecLin ((dividedSquareK k j).mulVecLin (cartanVector k l)) = 0
    rw [dividedSquare_cartan, map_zero]
  · change (raisingK k i).mulVecLin ((dividedSquareK k j).mulVecLin (rootVector k s)) = 0
    by_cases hs : s = negative (basisRoot j)
    · subst s
      rw [dividedSquare_negative, raising_root_zero k i _
        (simple_ne_negative j i hij.symm) (by omega)]
    · rw [dividedSquare_root_zero k j s hs, map_zero]

theorem orthogonal_dividedSquare_raising_zero (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    dividedSquareK k i * raisingK k j = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rcases a with l | s
  · change (dividedSquareK k i).mulVecLin ((raisingK k j).mulVecLin (cartanVector k l)) = 0
    rw [raising_cartan, map_zsmul, dividedSquare_root_zero k i _
      (simple_ne_negative j i hij.symm), smul_zero]
  · change (dividedSquareK k i).mulVecLin ((raisingK k j).mulVecLin (rootVector k s)) = 0
    by_cases hs : s = negative (basisRoot j)
    · subst s
      rw [raising_negative, dividedSquare_cartan]
    · by_cases hp : pairingHom (basisRoot j).val s.val = -1
      · have hn : reflectionPerm (basisRoot j) s ≠ negative (basisRoot i) := by
          intro he
          have ht := congrArg (fun u : Root => pairingHom (basisRoot j).val u.val) he
          rw [pairing_reflected, hp, root_pairing_self, negative_val, map_neg,
            pairingHom_symmetric (basisRoot j).val (basisRoot i).val, hc] at ht
          norm_num at ht
        rw [raising_root_reflection k j s hp, dividedSquare_root_zero k i _ hn]
      · rw [raising_root_zero k j s hs hp, map_zero]

theorem distinct_dividedSquare_mul_zero (i j : Fin 8) (hij : i ≠ j) :
    dividedSquareK k i * dividedSquareK k j = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rcases a with l | s
  · change (dividedSquareK k i).mulVecLin
      ((dividedSquareK k j).mulVecLin (cartanVector k l)) = 0
    rw [dividedSquare_cartan, map_zero]
  · change (dividedSquareK k i).mulVecLin
      ((dividedSquareK k j).mulVecLin (rootVector k s)) = 0
    by_cases hs : s = negative (basisRoot j)
    · subst s
      rw [dividedSquare_negative, dividedSquare_root_zero k i _
        (simple_ne_negative j i hij.symm)]
    · rw [dividedSquare_root_zero k j s hs, map_zero]

theorem orthogonal_rootHom_commutation (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) (s t : k) :
    rootHom k i (Multiplicative.ofAdd s) * rootHom k j (Multiplicative.ofAdd t) =
      rootHom k j (Multiplicative.ofAdd t) * rootHom k i (Multiplicative.ofAdd s) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = 0 :=
    (pairingHom_symmetric _ _).trans hc
  apply Units.ext
  change (rootHom k i (Multiplicative.ofAdd s)).val * (rootHom k j (Multiplicative.ofAdd t)).val =
    (rootHom k j (Multiplicative.ofAdd t)).val * (rootHom k i (Multiplicative.ofAdd s)).val
  rw [rootHom_val, rootHom_val]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, orthogonal_raising_dividedSquare_zero k i j hij hc,
    orthogonal_raising_dividedSquare_zero k j i hij.symm hji,
    orthogonal_dividedSquare_raising_zero k i j hij hc,
    orthogonal_dividedSquare_raising_zero k j i hij.symm hji,
    distinct_dividedSquare_mul_zero k i j hij, distinct_dividedSquare_mul_zero k j i hij.symm,
    smul_zero, add_zero, zero_add, orthogonal_raising_commute k i j hij hc, mul_comm t s]
  abel

end Feit.TypeA4PairOrthogonalRootParametersR22
