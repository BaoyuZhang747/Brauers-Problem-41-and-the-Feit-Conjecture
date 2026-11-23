import Feit.TypeA4PairAdjacentDividedSerreR22

/-! Literal columns of the adjacent commutator E_i E_j-E_j E_i. These are
derived on the original Cartan/root labels, including their signs, before
identifying the operator with a Weyl conjugate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentRootColumnsR22
open TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21 TypeA4PairRankOneStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairMixedRootColumnsR22 TypeA4PairAdjacentDividedSerreR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def adjacentRaising (i j : Fin 8) : Matrix Index Index k :=
  raisingK k i * raisingK k j - raisingK k j * raisingK k i

theorem adjacentRaising_apply (i j : Fin 8) (v : Index → k) :
    (adjacentRaising k i j).mulVecLin v =
      (raisingK k i).mulVecLin ((raisingK k j).mulVecLin v) -
        (raisingK k j).mulVecLin ((raisingK k i).mulVecLin v) := by
  simp only [adjacentRaising, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec]

theorem adjacentRaising_swap (i j : Fin 8) :
    adjacentRaising k j i = -(adjacentRaising k i j) := by
  simp only [adjacentRaising]
  abel

theorem raising_zero_of_pairings (i : Fin 8) (s : Root)
    (hneg : pairingHom (basisRoot i).val s.val ≠ -2)
    (hone : pairingHom (basisRoot i).val s.val ≠ -1) :
    (raisingK k i).mulVecLin (rootVector k s) = 0 := by
  apply raising_root_zero k i s _ hone
  intro he
  exact hneg ((pairing_neg_two_iff (basisRoot i) s).mpr he)

theorem adjacentRaising_cartan (i j l : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (adjacentRaising k i j).mulVecLin (cartanVector k l) =
      (|CartanMatrix.E₈ j l| - |CartanMatrix.E₈ i l| : ℤ) •
        rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  rw [adjacentRaising_apply, raising_cartan, map_zsmul, raising_root_reflection k i _ hc,
    raising_cartan, map_zsmul, raising_root_reflection k j _ hji,
    ← adjacent_reflection_swap _ _ hc, sub_zsmul]
  abel

theorem adjacentRaising_negative_left (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (adjacentRaising k i j).mulVecLin (rootVector k (negative (basisRoot i))) =
      -rootVector k (basisRoot j) := by
  have hp : pairingHom (basisRoot j).val (negative (basisRoot i)).val = 1 := by
    rw [negative_val, map_neg, pairingHom_symmetric (basisRoot j).val (basisRoot i).val, hc]
    norm_num
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hC : CartanMatrix.E₈ j i = -1 := by
    simpa only [basisRoot, pairingHom_basis] using hji
  rw [adjacentRaising_apply, raising_zero_of_pairings k j _ (by omega) (by omega),
    map_zero, raising_negative, raising_cartan, hC]
  norm_num only [abs_neg, abs_one, one_zsmul, zero_sub]

theorem adjacentRaising_negative_right (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (adjacentRaising k i j).mulVecLin (rootVector k (negative (basisRoot j))) =
      rootVector k (basisRoot i) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have h := adjacentRaising_negative_left k j i hij.symm hji
  rw [adjacentRaising_swap] at h
  simpa only [Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_inj] using h

theorem adjacentRaising_root_zero (i j : Fin 8) (s : Root)
    (hi2 : pairingHom (basisRoot i).val s.val ≠ -2)
    (hi1 : pairingHom (basisRoot i).val s.val ≠ -1)
    (hj2 : pairingHom (basisRoot j).val s.val ≠ -2)
    (hj1 : pairingHom (basisRoot j).val s.val ≠ -1) :
    (adjacentRaising k i j).mulVecLin (rootVector k s) = 0 := by
  rw [adjacentRaising_apply, raising_zero_of_pairings k i s hi2 hi1,
    raising_zero_of_pairings k j s hj2 hj1, map_zero, map_zero, sub_self]

theorem adjacentRaising_root_zero_left (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root)
    (hi : 0 < pairingHom (basisRoot i).val s.val)
    (hj : pairingHom (basisRoot j).val s.val = -1) :
    (adjacentRaising k i j).mulVecLin (rootVector k s) = 0 := by
  have hp : 0 ≤ pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val := by
    rw [pairing_reflected, hj, hc]
    omega
  rw [adjacentRaising_apply, raising_root_reflection k j s hj,
    raising_zero_of_pairings k i _ (by omega) (by omega),
    raising_zero_of_pairings k i s (by omega) (by omega), map_zero, sub_self]

theorem adjacentRaising_root_zero_right (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root)
    (hi : pairingHom (basisRoot i).val s.val = -1)
    (hj : 0 < pairingHom (basisRoot j).val s.val) :
    (adjacentRaising k i j).mulVecLin (rootVector k s) = 0 := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have h := adjacentRaising_root_zero_left k j i hji s hj hi
  rw [adjacentRaising_swap] at h
  simpa only [Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_eq_zero] using h

theorem adjacentRaising_root_left (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root)
    (hi : pairingHom (basisRoot i).val s.val = 0)
    (hj : pairingHom (basisRoot j).val s.val = -1) :
    (adjacentRaising k i j).mulVecLin (rootVector k s) =
      rootVector k (reflectionPerm (basisRoot i) (reflectionPerm (basisRoot j) s)) := by
  have hp : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val = -1 := by
    rw [pairing_reflected, hj, hc, hi]
    norm_num
  rw [adjacentRaising_apply, raising_root_reflection k j s hj,
    raising_root_reflection k i _ hp, raising_zero_of_pairings k i s (by omega) (by omega),
    map_zero, sub_zero]

theorem adjacentRaising_root_right (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root)
    (hi : pairingHom (basisRoot i).val s.val = -1)
    (hj : pairingHom (basisRoot j).val s.val = 0) :
    (adjacentRaising k i j).mulVecLin (rootVector k s) =
      -rootVector k (reflectionPerm (basisRoot j) (reflectionPerm (basisRoot i) s)) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have h := adjacentRaising_root_left k j i hji s hj hi
  rw [adjacentRaising_swap] at h
  have hn := congrArg Neg.neg h
  simpa only [Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_neg] using hn

theorem adjacentRaising_root_both_negative (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root)
    (hi : pairingHom (basisRoot i).val s.val = -1)
    (hj : pairingHom (basisRoot j).val s.val = -1) :
    (adjacentRaising k i j).mulVecLin (rootVector k s) =
      cartanVector k i - cartanVector k j := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hri : reflectionPerm (basisRoot j) s = negative (basisRoot i) := by
    apply (pairing_neg_two_iff (basisRoot i) _).mp
    rw [pairing_reflected, hi, hj, hc]
    norm_num
  have hrj : reflectionPerm (basisRoot i) s = negative (basisRoot j) := by
    apply (pairing_neg_two_iff (basisRoot j) _).mp
    rw [pairing_reflected, hi, hj, hji]
    norm_num
  rw [adjacentRaising_apply, raising_root_reflection k j s hj, hri, raising_negative,
    raising_root_reflection k i s hi, hrj, raising_negative]

end Feit.TypeA4PairAdjacentRootColumnsR22
