import Feit.TypeA4PairSimpleRootGeometryR22
import Feit.TypeA4PairLoweringColumnsR21

/-! Actual raising and lowering operators at distinct simple roots commute.
The original root geometry supplies every mixed path and exceptional column;
no Chevalley commutator relation or model comparison is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairMixedRootColumnsR22
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21 TypeA4PairRankOneStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairLoweringColumnsR21 TypeA4PairSimpleRootGeometryR22

attribute [local instance] rootFintype

theorem lower_target_ne_negative (i j : Fin 8) (hij : i ≠ j) (s : Root)
    (hp : pairingHom (basisRoot j).val s.val = 1) :
    reflectionPerm (basisRoot j) s ≠ negative (basisRoot i) := by
  intro h
  have hv := congrArg Subtype.val h
  change s.val - pairingHom (basisRoot j).val s.val • (basisRoot j).val =
    (negative (basisRoot i)).val at hv
  rw [hp, one_zsmul, negative_val] at hv
  apply distinct_simple_difference_not_root j i hij.symm s
  calc
    s.val = (s.val - (basisRoot j).val) + (basisRoot j).val := (sub_add_cancel _ _).symm
    _ = -(basisRoot i).val + (basisRoot j).val := congrArg (fun x => x + (basisRoot j).val) hv
    _ = (basisRoot j).val - (basisRoot i).val := by abel

theorem raise_target_ne_positive (i j : Fin 8) (hij : i ≠ j) (s : Root)
    (hp : pairingHom (basisRoot i).val s.val = -1) :
    reflectionPerm (basisRoot i) s ≠ basisRoot j := by
  intro h
  have hv := congrArg Subtype.val h
  change s.val - pairingHom (basisRoot i).val s.val • (basisRoot i).val = (basisRoot j).val at hv
  rw [hp, neg_one_zsmul, sub_neg_eq_add] at hv
  apply distinct_simple_difference_not_root j i hij.symm s
  exact (eq_sub_iff_add_eq).mpr hv

theorem adjacent_reflection_return (r s : Root) (hp : pairingHom r.val s.val = -1) :
    reflectionPerm s (reflectionPerm r s) = r := by
  have hsr : pairingHom s.val r.val = -1 := (pairingHom_symmetric _ _).trans hp
  have hnext : pairingHom s.val (reflectionPerm r s).val = 1 := by
    rw [pairing_reflected, root_pairing_self, hsr, hp]
    norm_num
  apply Subtype.ext
  change (reflectionPerm r s).val - pairingHom s.val (reflectionPerm r s).val • s.val = r.val
  rw [hnext, one_zsmul]
  change (s.val - pairingHom r.val s.val • r.val) - s.val = r.val
  rw [hp, neg_one_zsmul, sub_neg_eq_add]
  abel

variable (k : Type*) [CommRing k]

theorem negateVector_twice (v : Index → k) :
    negateVector k (negateVector k v) = v := by
  ext (i | r)
  · rfl
  · change v (.inr (negative (negative r))) = v (.inr r)
    rw [negative_involutive]

theorem raising_root_reflection (i : Fin 8) (s : Root)
    (hp : pairingHom (basisRoot i).val s.val = -1) :
    (raisingK k i).mulVecLin (rootVector k s) =
      rootVector k (reflectionPerm (basisRoot i) s) := by
  rw [reflection_of_pairing_neg_one (basisRoot i) s hp]
  exact raising_root_add k i s hp

theorem mixed_cartan (i j l : Fin 8) (hij : i ≠ j) :
    (raisingK k i).mulVecLin ((loweringK k j).mulVecLin (cartanVector k l)) =
      (loweringK k j).mulVecLin ((raisingK k i).mulVecLin (cartanVector k l)) := by
  have hpos := simple_ne i j hij
  have hneg : negative (basisRoot j) ≠ negative (basisRoot i) := by
    intro h
    exact hpos (negative_involutive.injective h).symm
  have hp := simple_pairing_cases j i hij.symm
  have hn : pairingHom (basisRoot i).val (negative (basisRoot j)).val ≠ -1 := by
    rw [negative_val, map_neg, pairingHom_symmetric]
    omega
  rw [lowering_cartan, map_zsmul, raising_root_zero k i _ hneg hn, smul_zero,
    raising_cartan, map_zsmul, lowering_root_zero k j _ hpos (by omega), smul_zero]

theorem mixed_positive (i j : Fin 8) (hij : i ≠ j) :
    (raisingK k i).mulVecLin ((loweringK k j).mulVecLin (rootVector k (basisRoot j))) =
      (loweringK k j).mulVecLin ((raisingK k i).mulVecLin (rootVector k (basisRoot j))) := by
  have hneg := simple_ne_negative j i hij.symm
  rcases simple_pairing_cases i j hij with hp | hp
  · rw [lowering_positive, raising_cartan]
    have hc : CartanMatrix.E₈ i j = 0 := by simpa only [basisRoot, pairingHom_basis] using hp
    rw [hc, abs_zero, zero_zsmul, raising_root_zero k i _ hneg (by omega), map_zero]
  · rw [lowering_positive, raising_cartan]
    have hc : CartanMatrix.E₈ i j = -1 := by simpa only [basisRoot, pairingHom_basis] using hp
    have ht : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) (basisRoot j)).val = 1 := by
      rw [pairing_reflected, root_pairing_self, pairingHom_symmetric (basisRoot j).val (basisRoot i).val, hp]
      norm_num
    rw [hc]
    norm_num only [abs_neg, abs_one, one_zsmul]
    rw [raising_root_reflection k i _ hp, lowering_root_reflection k j _ ht,
      adjacent_reflection_return _ _ hp]

theorem mixed_negative (i j : Fin 8) (hij : i ≠ j) :
    (raisingK k i).mulVecLin ((loweringK k j).mulVecLin (rootVector k (negative (basisRoot i)))) =
      (loweringK k j).mulVecLin ((raisingK k i).mulVecLin (rootVector k (negative (basisRoot i)))) := by
  have h := mixed_positive k j i hij.symm
  have hn := congrArg (negateVector k) h
  simpa only [loweringK, matrixNegation_mulVec, negateVector_root,
    negative_involutive (basisRoot i), negateVector_twice] using hn.symm

theorem mixed_ordinary (i j : Fin 8) (hij : i ≠ j) (s : Root)
    (hsi : s ≠ negative (basisRoot i)) (hsj : s ≠ basisRoot j) :
    (raisingK k i).mulVecLin ((loweringK k j).mulVecLin (rootVector k s)) =
      (loweringK k j).mulVecLin ((raisingK k i).mulVecLin (rootVector k s)) := by
  by_cases hi : pairingHom (basisRoot i).val s.val = -1
  · by_cases hj : pairingHom (basisRoot j).val s.val = 1
    · have hln := lower_target_ne_negative i j hij s hj
      have hrp := raise_target_ne_positive i j hij s hi
      rcases simple_pairing_cases i j hij with hc | hc
      · have hli : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val = -1 := by
          rw [pairing_reflected, hc, mul_zero, sub_zero, hi]
        have hrj : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val = 1 := by
          rw [pairing_reflected, pairingHom_symmetric (basisRoot j).val (basisRoot i).val,
            hc, mul_zero, sub_zero, hj]
        rw [lowering_root_reflection k j s hj, raising_root_reflection k i _ hli,
          raising_root_reflection k i s hi, lowering_root_reflection k j _ hrj,
          orthogonal_reflection_diamond _ _ _ hc]
      · have hli : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val ≠ -1 := by
          intro h; exact hsi (adjacent_lower_raise_extreme _ _ _ hc hj h)
        have hrj : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val ≠ 1 := by
          intro h; exact hsj (adjacent_raise_lower_extreme _ _ _ hc hi h)
        rw [lowering_root_reflection k j s hj, raising_root_zero k i _ hln hli,
          raising_root_reflection k i s hi, lowering_root_zero k j _ hrp hrj]
    · have hrp := raise_target_ne_positive i j hij s hi
      have hrj : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val ≠ 1 := by
        intro h
        rcases simple_pairing_cases i j hij with hc | hc
        · rw [pairing_reflected, pairingHom_symmetric (basisRoot j).val (basisRoot i).val,
            hc, mul_zero, sub_zero] at h
          exact hj h
        · exact hsj (adjacent_raise_lower_extreme _ _ _ hc hi h)
      rw [lowering_root_zero k j s hsj hj, map_zero,
        raising_root_reflection k i s hi, lowering_root_zero k j _ hrp hrj]
  · by_cases hj : pairingHom (basisRoot j).val s.val = 1
    · have hln := lower_target_ne_negative i j hij s hj
      have hli : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val ≠ -1 := by
        intro h
        rcases simple_pairing_cases i j hij with hc | hc
        · rw [pairing_reflected, hc, mul_zero, sub_zero] at h
          exact hi h
        · exact hsi (adjacent_lower_raise_extreme _ _ _ hc hj h)
      rw [lowering_root_reflection k j s hj, raising_root_zero k i _ hln hli,
        raising_root_zero k i s hsi hi, map_zero]
    · rw [lowering_root_zero k j s hsj hj, map_zero, raising_root_zero k i s hsi hi, map_zero]

theorem raising_lowering_commute (i j : Fin 8) (hij : i ≠ j) :
    raisingK k i * loweringK k j = loweringK k j * raisingK k i := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec]
  rcases a with l | s
  · exact mixed_cartan k i j l hij
  · by_cases hsj : s = basisRoot j
    · subst s; exact mixed_positive k i j hij
    · by_cases hsi : s = negative (basisRoot i)
      · subst s; exact mixed_negative k i j hij
      · exact mixed_ordinary k i j hij s hsi hsj

end Feit.TypeA4PairMixedRootColumnsR22
