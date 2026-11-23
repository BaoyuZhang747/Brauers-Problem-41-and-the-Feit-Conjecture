import Feit.TypeA4PairAdjacentWeylRaisingR22

/-! The adjacent divided-square and parameter conjugation on the original
matrix carrier. The quadratic coefficient is the literal -E_i D_j E_i,
proved by its columns without cancelling two, including characteristic two. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentWeylParametersR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairRankOneStringsR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairRootColumnsR21
open TypeA4PairSimpleRootGeometryR22 TypeA4PairMixedRootColumnsR22
open TypeA4PairSignedWeylActionR21 TypeA4PairAdjacentRootColumnsR22
open TypeA4PairAdjacentWeylRaisingR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def adjacentDividedSquare (i j : Fin 8) : Matrix Index Index k :=
  -(raisingK k i * dividedSquareK k j * raisingK k i)

theorem adjacentDividedSquare_apply (i j : Fin 8) (v : Index → k) :
    (adjacentDividedSquare k i j).mulVecLin v =
      -(raisingK k i).mulVecLin
        ((dividedSquareK k j).mulVecLin ((raisingK k i).mulVecLin v)) := by
  simp only [adjacentDividedSquare, Matrix.mulVecLin_apply, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec]

theorem adjacentDividedSquare_cartan (i j l : Fin 8) (hij : i ≠ j) :
    (adjacentDividedSquare k i j).mulVecLin (cartanVector k l) = 0 := by
  rw [adjacentDividedSquare_apply, raising_cartan, map_zsmul,
    dividedSquare_root_zero k j (basisRoot i) (simple_ne_negative i j hij),
    smul_zero, map_zero, neg_zero]

theorem reflection_negative_label (r s : Root) :
    reflectionPerm r (negative s) = negative (reflectionPerm r s) := by
  apply Subtype.ext
  change reflection r.val (negative s).val = (negative (reflectionPerm r s)).val
  rw [negative_val, negative_val]
  exact map_neg (reflectionEquiv r.val r.property) s.val

theorem adjacentDividedSquare_negative_sum (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (adjacentDividedSquare k i j).mulVecLin
        (rootVector k (reflectionPerm (basisRoot i) (negative (basisRoot j)))) =
      -rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) := by
  have hp : pairingHom (basisRoot i).val (negative (basisRoot j)).val = 1 := by
    rw [negative_val, map_neg, hc]
    norm_num
  have hr : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot i) (negative (basisRoot j))).val = -1 := by
    rw [pairing_reflection, hp]
  rw [adjacentDividedSquare_apply, raising_root_reflection k i _ hr, reflection_twice,
    dividedSquare_negative, raising_root_reflection k i _ hc]

theorem adjacentDividedSquare_root_zero (i j : Fin 8) (s : Root)
    (hs : s ≠ reflectionPerm (basisRoot i) (negative (basisRoot j))) :
    (adjacentDividedSquare k i j).mulVecLin (rootVector k s) = 0 := by
  by_cases hn : s = negative (basisRoot i)
  · rw [hn, adjacentDividedSquare_apply, raising_negative, dividedSquare_cartan,
      map_zero, neg_zero]
  by_cases hp : pairingHom (basisRoot i).val s.val = -1
  · have hr : reflectionPerm (basisRoot i) s ≠ negative (basisRoot j) := by
      intro he
      apply hs
      simpa only [reflection_twice] using congrArg (reflectionPerm (basisRoot i)) he
    rw [adjacentDividedSquare_apply, raising_root_reflection k i s hp,
      dividedSquare_root_zero k j _ hr, map_zero, neg_zero]
  · rw [adjacentDividedSquare_apply, raising_root_zero k i s hn hp,
      map_zero, map_zero, neg_zero]

theorem adjacent_weyl_divided_cartan (i j l : Fin 8) (hij : i ≠ j) :
    (simpleUnit k i).val.mulVecLin ((dividedSquareK k j).mulVecLin (cartanVector k l)) =
      (adjacentDividedSquare k i j).mulVecLin
        ((simpleUnit k i).val.mulVecLin (cartanVector k l)) := by
  rw [dividedSquare_cartan, map_zero, simpleUnit_cartan, map_sub, map_zsmul,
    adjacentDividedSquare_cartan k i j l hij, adjacentDividedSquare_cartan k i j i hij,
    smul_zero, sub_zero]

theorem adjacent_weyl_divided_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root) :
    (simpleUnit k i).val.mulVecLin ((dividedSquareK k j).mulVecLin (rootVector k s)) =
      (adjacentDividedSquare k i j).mulVecLin
        ((simpleUnit k i).val.mulVecLin (rootVector k s)) := by
  by_cases hs : s = negative (basisRoot j)
  · subst s
    have hp : pairingHom (basisRoot i).val (negative (basisRoot j)).val = 1 := by
      rw [negative_val, map_neg, hc]
      norm_num
    rw [dividedSquare_negative, (simpleUnit_ordinary k i (basisRoot j) hc).1,
      simpleUnit_pairing_one k i _ hp, map_neg, adjacentDividedSquare_negative_sum k i j hc,
      neg_neg]
  · have hr : reflectionPerm (basisRoot i) s ≠
        reflectionPerm (basisRoot i) (negative (basisRoot j)) := by
      exact fun h => hs ((reflectionPerm (basisRoot i)).injective h)
    rw [dividedSquare_root_zero k j s hs, map_zero, simpleUnit_root]
    split_ifs <;> simp only [map_neg, adjacentDividedSquare_root_zero k i j _ hr, neg_zero]

theorem simpleUnit_dividedSquare_adjacent (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val * dividedSquareK k j =
      adjacentDividedSquare k i j * (simpleUnit k i).val := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec]
  rcases a with l | s
  · exact adjacent_weyl_divided_cartan k i j l hij
  · exact adjacent_weyl_divided_root k i j hc s

theorem simpleUnit_conjugates_dividedSquare_adjacent (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val * dividedSquareK k j * (simpleUnit k i).inv =
      -(raisingK k i * dividedSquareK k j * raisingK k i) := by
  rw [simpleUnit_dividedSquare_adjacent k i j hij hc, mul_assoc, Units.val_inv, mul_one]
  rfl

theorem simpleUnit_rootHom_adjacent_values (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    (simpleUnit k i).val * (rootHom k j (Multiplicative.ofAdd t)).val =
      (1 + t • adjacentRaising k i j + t ^ 2 • adjacentDividedSquare k i j) *
        (simpleUnit k i).val := by
  rw [rootHom_val]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm]
  rw [simpleUnit_raising_adjacent k i j hij hc, simpleUnit_dividedSquare_adjacent k i j hij hc]
  simp only [smul_mul_assoc]

theorem simpleUnit_conjugates_rootHom_adjacent (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    (simpleUnit k i).val * (rootHom k j (Multiplicative.ofAdd t)).val * (simpleUnit k i).inv =
      1 + t • (raisingK k i * raisingK k j - raisingK k j * raisingK k i) -
        t ^ 2 • (raisingK k i * dividedSquareK k j * raisingK k i) := by
  rw [simpleUnit_rootHom_adjacent_values k i j hij hc, mul_assoc, Units.val_inv, mul_one]
  simp only [adjacentRaising, adjacentDividedSquare, smul_neg, sub_eq_add_neg]

end Feit.TypeA4PairAdjacentWeylParametersR22
