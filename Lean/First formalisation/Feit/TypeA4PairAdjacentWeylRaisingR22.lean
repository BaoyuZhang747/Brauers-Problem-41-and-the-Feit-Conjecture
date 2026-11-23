import Feit.TypeA4PairAdjacentRootColumnsR22
import Feit.TypeA4PairSignedWeylActionR21

/-! The literal adjacent Weyl-generator intertwining identity. Every Cartan
and root column is checked on the original carrier, with the sign derived
from the actual unit action rather than an assumed root-group comparison. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentWeylRaisingR22
open TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21 TypeA4PairRankOneStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairMixedRootColumnsR22 TypeA4PairAdjacentDividedSerreR22
open TypeA4PairAdjacentRootColumnsR22 TypeA4PairSignedWeylActionR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem adjacent_weyl_cartan (i j l : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val.mulVecLin ((raisingK k j).mulVecLin (cartanVector k l)) =
      (adjacentRaising k i j).mulVecLin ((simpleUnit k i).val.mulVecLin (cartanVector k l)) := by
  have hCji : CartanMatrix.E₈ j i = -1 := by
    have hji := (pairingHom_symmetric (basisRoot j).val (basisRoot i).val).trans hc
    simpa only [basisRoot, pairingHom_basis] using hji
  have hCii : CartanMatrix.E₈ i i = 2 := by
    simpa only [basisRoot, pairingHom_basis] using root_pairing_self (basisRoot i)
  have hown : (adjacentRaising k i j).mulVecLin (cartanVector k i) =
      -rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) := by
    rw [adjacentRaising_cartan k i j i hc, hCji, hCii]
    norm_num
  rw [raising_cartan, map_zsmul, (simpleUnit_ordinary k i (basisRoot j) hc).1,
    simpleUnit_cartan, map_sub, map_zsmul, hown, adjacentRaising_cartan k i j l hc,
    sub_zsmul, smul_neg]
  abel

theorem adjacent_weyl_negative_left (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val.mulVecLin
        ((raisingK k j).mulVecLin (rootVector k (negative (basisRoot i)))) =
      (adjacentRaising k i j).mulVecLin
        ((simpleUnit k i).val.mulVecLin (rootVector k (negative (basisRoot i)))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hp : pairingHom (basisRoot j).val (negative (basisRoot i)).val = 1 := by
    rw [negative_val, map_neg, hji]
    norm_num
  rw [raising_zero_of_pairings k j _ (by omega) (by omega), map_zero,
    (simpleUnit_exceptional k i).1,
    adjacentRaising_root_zero_left k i j hc (basisRoot i) (by rw [root_pairing_self]; norm_num) hji]

theorem adjacent_weyl_positive_left (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val.mulVecLin ((raisingK k j).mulVecLin (rootVector k (basisRoot i))) =
      (adjacentRaising k i j).mulVecLin ((simpleUnit k i).val.mulVecLin (rootVector k (basisRoot i))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  rw [raising_root_reflection k j _ hji, ← adjacent_reflection_swap _ _ hc,
    (simpleUnit_ordinary k i (basisRoot j) hc).2, (simpleUnit_exceptional k i).2.2,
    adjacentRaising_negative_left k i j hij hc]

theorem adjacent_weyl_negative_right (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val.mulVecLin
        ((raisingK k j).mulVecLin (rootVector k (negative (basisRoot j)))) =
      (adjacentRaising k i j).mulVecLin
        ((simpleUnit k i).val.mulVecLin (rootVector k (negative (basisRoot j)))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hp : pairingHom (basisRoot i).val (negative (basisRoot j)).val = 1 := by
    rw [negative_val, map_neg, hc]
    norm_num
  have pi : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot i) (negative (basisRoot j))).val = -1 := by
    rw [pairing_reflection, hp]
  have pj : pairingHom (basisRoot j).val
      (reflectionPerm (basisRoot i) (negative (basisRoot j))).val = -1 := by
    rw [pairing_reflected, hp, hji, negative_val, map_neg, root_pairing_self]
    norm_num
  have hC : CartanMatrix.E₈ i j = -1 := by
    simpa only [basisRoot, pairingHom_basis] using hc
  rw [raising_negative, simpleUnit_cartan, hC, simpleUnit_pairing_one k i _ hp,
    map_neg, adjacentRaising_root_both_negative k i j hc _ pi pj]
  norm_num only [abs_neg, abs_one, one_zsmul]
  abel

theorem adjacent_weyl_positive_right (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val.mulVecLin ((raisingK k j).mulVecLin (rootVector k (basisRoot j))) =
      (adjacentRaising k i j).mulVecLin ((simpleUnit k i).val.mulVecLin (rootVector k (basisRoot j))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have pi : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) (basisRoot j)).val = 1 := by
    rw [pairing_reflection, hc]
    norm_num
  have pj : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) (basisRoot j)).val = 1 := by
    rw [pairing_reflected, hc, hji, root_pairing_self]
    norm_num
  rw [raising_positive, map_zero, (simpleUnit_ordinary k i (basisRoot j) hc).1,
    adjacentRaising_root_zero k i j _ (by omega) (by omega) (by omega) (by omega)]

theorem adjacent_weyl_ordinary (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root)
    (hi : pairingHom (basisRoot i).val s.val = -1 ∨
      pairingHom (basisRoot i).val s.val = 0 ∨ pairingHom (basisRoot i).val s.val = 1)
    (hj : pairingHom (basisRoot j).val s.val = -1 ∨
      pairingHom (basisRoot j).val s.val = 0 ∨ pairingHom (basisRoot j).val s.val = 1) :
    (simpleUnit k i).val.mulVecLin ((raisingK k j).mulVecLin (rootVector k s)) =
      (adjacentRaising k i j).mulVecLin ((simpleUnit k i).val.mulVecLin (rootVector k s)) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have pi : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) s).val =
      -pairingHom (basisRoot i).val s.val := pairing_reflection _ _
  have pj : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val =
      pairingHom (basisRoot j).val s.val + pairingHom (basisRoot i).val s.val := by
    rw [pairing_reflected, hji]
    ring
  have pij : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val =
      pairingHom (basisRoot i).val s.val + pairingHom (basisRoot j).val s.val := by
    rw [pairing_reflected, hc]
    ring
  rcases hi with hi | hi | hi
  · rcases hj with hj | hj | hj
    · have hri : reflectionPerm (basisRoot j) s = negative (basisRoot i) := by
        apply (pairing_neg_two_iff (basisRoot i) _).mp
        omega
      have hrj : reflectionPerm (basisRoot i) s = negative (basisRoot j) := by
        apply (pairing_neg_two_iff (basisRoot j) _).mp
        omega
      rw [raising_root_reflection k j s hj, hri, (simpleUnit_exceptional k i).1,
        (simpleUnit_ordinary k i s hi).1, hrj, adjacentRaising_negative_right k i j hij hc]
    · rw [raising_zero_of_pairings k j s (by omega) (by omega), map_zero,
        (simpleUnit_ordinary k i s hi).1,
        adjacentRaising_root_zero_left k i j hc _ (by omega) (by omega)]
    · rw [raising_zero_of_pairings k j s (by omega) (by omega), map_zero,
        (simpleUnit_ordinary k i s hi).1,
        adjacentRaising_root_zero k i j _ (by omega) (by omega) (by omega) (by omega)]
  · rcases hj with hj | hj | hj
    · rw [raising_root_reflection k j s hj,
        (simpleUnit_ordinary k i _ (by omega)).1, simpleUnit_pairing_zero k i s hi,
        adjacentRaising_root_left k i j hc s hi hj]
    · rw [raising_zero_of_pairings k j s (by omega) (by omega), map_zero,
        simpleUnit_pairing_zero k i s hi,
        adjacentRaising_root_zero k i j s (by omega) (by omega) (by omega) (by omega)]
    · rw [raising_zero_of_pairings k j s (by omega) (by omega), map_zero,
        simpleUnit_pairing_zero k i s hi,
        adjacentRaising_root_zero k i j s (by omega) (by omega) (by omega) (by omega)]
  · rcases hj with hj | hj | hj
    · rw [raising_root_reflection k j s hj, simpleUnit_pairing_zero k i _ (by omega),
        simpleUnit_pairing_one k i s hi, map_neg,
        adjacentRaising_root_right k i j hc _ (by omega) (by omega), neg_neg, reflection_twice]
    · rw [raising_zero_of_pairings k j s (by omega) (by omega), map_zero,
        simpleUnit_pairing_one k i s hi, map_neg,
        adjacentRaising_root_zero_right k i j hc _ (by omega) (by omega), neg_zero]
    · rw [raising_zero_of_pairings k j s (by omega) (by omega), map_zero,
        simpleUnit_pairing_one k i s hi, map_neg,
        adjacentRaising_root_zero_right k i j hc _ (by omega) (by omega), neg_zero]

theorem adjacent_weyl_root (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root) :
    (simpleUnit k i).val.mulVecLin ((raisingK k j).mulVecLin (rootVector k s)) =
      (adjacentRaising k i j).mulVecLin ((simpleUnit k i).val.mulVecLin (rootVector k s)) := by
  by_cases hni : s = negative (basisRoot i)
  · subst s
    exact adjacent_weyl_negative_left k i j hij hc
  by_cases hpi : s = basisRoot i
  · subst s
    exact adjacent_weyl_positive_left k i j hij hc
  by_cases hnj : s = negative (basisRoot j)
  · subst s
    exact adjacent_weyl_negative_right k i j hij hc
  by_cases hpj : s = basisRoot j
  · subst s
    exact adjacent_weyl_positive_right k i j hc
  have hi := pairing_bounds (basisRoot i) s
  have hj := pairing_bounds (basisRoot j) s
  have hi2 : pairingHom (basisRoot i).val s.val ≠ 2 := fun h =>
    hpi ((pairing_two_iff (basisRoot i) s).mp h)
  have hin : pairingHom (basisRoot i).val s.val ≠ -2 := fun h =>
    hni ((pairing_neg_two_iff (basisRoot i) s).mp h)
  have hj2 : pairingHom (basisRoot j).val s.val ≠ 2 := fun h =>
    hpj ((pairing_two_iff (basisRoot j) s).mp h)
  have hjn : pairingHom (basisRoot j).val s.val ≠ -2 := fun h =>
    hnj ((pairing_neg_two_iff (basisRoot j) s).mp h)
  exact adjacent_weyl_ordinary k i j hij hc s (by omega) (by omega)

theorem simpleUnit_raising_adjacent (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val * raisingK k j =
      adjacentRaising k i j * (simpleUnit k i).val := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec]
  rcases a with l | s
  · exact adjacent_weyl_cartan k i j l hc
  · exact adjacent_weyl_root k i j hij hc s

theorem simpleUnit_conjugates_raising_adjacent (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val * raisingK k j * (simpleUnit k i).inv =
      raisingK k i * raisingK k j - raisingK k j * raisingK k i := by
  rw [simpleUnit_raising_adjacent k i j hij hc, mul_assoc, Units.val_inv, mul_one]
  rfl

end Feit.TypeA4PairAdjacentWeylRaisingR22
