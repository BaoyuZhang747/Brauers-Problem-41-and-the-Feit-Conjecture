import Feit.TypeA4PairRankOneFactorizationR21

/-! The SAME simple Weyl word conjugates its positive root parameter to the
opposite parameter with the derived minus sign. The actual column actions
also give the parameterized rank-one relation, without a Chevalley premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneConjugationR21
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneStringsR21 TypeA4PairRootColumnsR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairLoweringColumnsR21
open TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21
open TypeA4PairTorusRootConjugationR21 TypeA4PairTorusOppositeConjugationR21
open TypeA4PairFundamentalTorusR21 TypeA4PairRankOneFactorizationR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem simpleUnit_raising (i : Fin 8) :
    (simpleUnit k i).val * raisingK k i =
      -(loweringK k i) * (simpleUnit k i).val := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec]
  rcases a with j | s
  · change (simpleUnit k i).val.mulVecLin ((raisingK k i).mulVecLin (cartanVector k j)) =
      -((loweringK k i).mulVecLin ((simpleUnit k i).val.mulVecLin (cartanVector k j)))
    rw [raising_cartan, map_zsmul, (simpleUnit_exceptional k i).2.2,
      simpleUnit_cartan, map_sub, map_zsmul, lowering_cartan, lowering_own_cartan,
      two_zsmul, smul_add]
    abel
  · change (simpleUnit k i).val.mulVecLin ((raisingK k i).mulVecLin (rootVector k s)) =
      -((loweringK k i).mulVecLin ((simpleUnit k i).val.mulVecLin (rootVector k s)))
    rcases pairing_cases (basisRoot i) s with hp | hp | hp | hp | hp
    · rw [(pairing_neg_two_iff (basisRoot i) s).mp hp, raising_negative,
        (simpleUnit_exceptional k i).2.1, (simpleUnit_exceptional k i).1,
        lowering_positive]
    · have ht : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) s).val = 1 := by
        rw [pairing_reflection, hp]
        norm_num
      have hE : (raisingK k i).mulVecLin (rootVector k s) =
          rootVector k (reflectionPerm (basisRoot i) s) := by
        rw [reflection_of_pairing_neg_one (basisRoot i) s hp]
        exact raising_root_add k i s hp
      rw [hE, (simpleUnit_ordinary k i s hp).2, (simpleUnit_ordinary k i s hp).1,
        lowering_root_reflection k i _ ht, reflection_twice]
    · have hspos : s ≠ basisRoot i := by
        intro h; have := (pairing_two_iff (basisRoot i) s).mpr h; omega
      have hsneg : s ≠ negative (basisRoot i) := by
        intro h; have := (pairing_neg_two_iff (basisRoot i) s).mpr h; omega
      rw [raising_root_zero k i s hsneg (by omega), map_zero,
        simpleUnit_pairing_zero k i s hp, lowering_root_zero k i s hspos (by omega), neg_zero]
    · have hsneg : s ≠ negative (basisRoot i) := by
        intro h; have := (pairing_neg_two_iff (basisRoot i) s).mpr h; omega
      have ht : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) s).val = -1 := by
        rw [pairing_reflection, hp]
      have htpos : reflectionPerm (basisRoot i) s ≠ basisRoot i := by
        intro h
        have := (pairing_two_iff (basisRoot i) (reflectionPerm (basisRoot i) s)).mpr h
        omega
      rw [raising_root_zero k i s hsneg (by omega), map_zero,
        simpleUnit_pairing_one k i s hp, map_neg,
        lowering_root_zero k i _ htpos (by omega), neg_zero, neg_zero]
    · rw [(pairing_two_iff (basisRoot i) s).mp hp, raising_positive, map_zero,
        (simpleUnit_exceptional k i).2.2, lowering_negative, neg_zero]

theorem simpleUnit_dividedSquare (i : Fin 8) :
    (simpleUnit k i).val * dividedSquareK k i =
      dividedLoweringK k i * (simpleUnit k i).val := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec]
  rcases a with j | s
  · change (simpleUnit k i).val.mulVecLin ((dividedSquareK k i).mulVecLin (cartanVector k j)) =
      (dividedLoweringK k i).mulVecLin ((simpleUnit k i).val.mulVecLin (cartanVector k j))
    rw [dividedSquare_cartan, map_zero, simpleUnit_cartan, map_sub, map_zsmul,
      dividedLowering_cartan, dividedLowering_cartan, smul_zero, sub_zero]
  · change (simpleUnit k i).val.mulVecLin ((dividedSquareK k i).mulVecLin (rootVector k s)) =
      (dividedLoweringK k i).mulVecLin ((simpleUnit k i).val.mulVecLin (rootVector k s))
    by_cases hs : s = negative (basisRoot i)
    · rw [hs, dividedSquare_negative, (simpleUnit_exceptional k i).2.2,
        (simpleUnit_exceptional k i).1, dividedLowering_positive]
    · have ht : reflectionPerm (basisRoot i) s ≠ basisRoot i := by
        intro h
        apply hs
        have hh := congrArg (reflectionPerm (basisRoot i)) h
        simpa only [reflection_twice, negative] using hh
      rw [dividedSquare_root_zero k i s hs, map_zero, simpleUnit_root]
      split_ifs <;> simp only [map_neg, dividedLowering_root_zero k i _ ht, neg_zero]

theorem simpleUnit_rootHom_commutation (i : Fin 8) (s : k) :
    simpleUnit k i * rootHom k i (Multiplicative.ofAdd s) =
      oppositeRootHom k i (Multiplicative.ofAdd (-s)) * simpleUnit k i := by
  apply Units.ext
  change (simpleUnit k i).val * (rootHom k i (Multiplicative.ofAdd s)).val =
    (oppositeRootHom k i (Multiplicative.ofAdd (-s))).val * (simpleUnit k i).val
  rw [rootHom_val, oppositeRootHom_val]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm]
  rw [simpleUnit_raising, simpleUnit_dividedSquare]
  simp only [smul_mul_assoc, neg_smul, smul_neg, neg_mul, neg_sq]

theorem simpleUnit_rootHom_conjugation (i : Fin 8) (s : k) :
    simpleUnit k i * rootHom k i (Multiplicative.ofAdd s) * (simpleUnit k i)⁻¹ =
      oppositeRootHom k i (Multiplicative.ofAdd (-s)) := by
  rw [simpleUnit_rootHom_commutation, mul_inv_cancel_right]

theorem rankOneUnit_rootHom_conjugation (i : Fin 8) (a : kˣ) (s : k) :
    rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd s) * (rankOneUnit k i a)⁻¹ =
      oppositeRootHom k i (Multiplicative.ofAdd (-((a⁻¹).val ^ 2 * s))) := by
  let T := torusUnit k (fundamentalPoint k i a)
  have hn : rankOneUnit k i a = T * simpleUnit k i * T⁻¹ :=
    (fundamental_conjugates_simple k i a).symm
  have hc : T * rootHom k i (Multiplicative.ofAdd ((a⁻¹).val * s)) * T⁻¹ =
      rootHom k i (Multiplicative.ofAdd s) := by
    simpa only [T, fundamentalPoint_simple, ← mul_assoc, Units.mul_inv, one_mul] using
      torus_rootHom_conjugation k (fundamentalPoint k i a) i ((a⁻¹).val * s)
  have hx : T⁻¹ * rootHom k i (Multiplicative.ofAdd s) * T =
      rootHom k i (Multiplicative.ofAdd ((a⁻¹).val * s)) := by
    rw [← hc]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, inv_mul_cancel, mul_one]
  rw [hn]
  calc
    (T * simpleUnit k i * T⁻¹) * rootHom k i (Multiplicative.ofAdd s) *
        (T * simpleUnit k i * T⁻¹)⁻¹ =
      T * (simpleUnit k i * (T⁻¹ * rootHom k i (Multiplicative.ofAdd s) * T) *
        (simpleUnit k i)⁻¹) * T⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = T * oppositeRootHom k i (Multiplicative.ofAdd (-((a⁻¹).val * s))) * T⁻¹ := by
      rw [hx, simpleUnit_rootHom_conjugation]
    _ = oppositeRootHom k i (Multiplicative.ofAdd (-((a⁻¹).val ^ 2 * s))) := by
      rw [show T = torusUnit k (fundamentalPoint k i a) from rfl,
        torus_oppositeRootHom_conjugation, fundamentalPoint_simple]
      congr 2
      ring

end Feit.TypeA4PairRankOneConjugationR21
