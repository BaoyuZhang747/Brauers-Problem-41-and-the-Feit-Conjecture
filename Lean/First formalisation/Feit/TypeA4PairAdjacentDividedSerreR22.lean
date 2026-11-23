import Feit.TypeA4PairMixedRootColumnsR22

/-! The adjacent divided Serre relation on the original matrix carrier.
The two exceptional columns are derived from literal root geometry, and all
ordinary three-step paths vanish. No division or cancellation of two is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentDividedSerreR22
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21 TypeA4PairRankOneStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairMixedRootColumnsR22

attribute [local instance] rootFintype

theorem adjacent_reflection_swap (r s : Root) (hrs : pairingHom r.val s.val = -1) :
    reflectionPerm r s = reflectionPerm s r := by
  have hsr : pairingHom s.val r.val = -1 := (pairingHom_symmetric _ _).trans hrs
  apply Subtype.ext
  change s.val - pairingHom r.val s.val • r.val = r.val - pairingHom s.val r.val • s.val
  rw [hrs, hsr, neg_one_zsmul, neg_one_zsmul, sub_neg_eq_add, sub_neg_eq_add, add_comm]

theorem adjacent_raise_to_negative (r s t : Root)
    (hrs : pairingHom r.val s.val = -1) (hst : pairingHom s.val t.val = -1)
    (ht : reflectionPerm s t = negative r) :
    pairingHom r.val t.val = -1 ∧ reflectionPerm r t = negative s := by
  have hp := congrArg (fun u : Root => pairingHom r.val u.val) ht
  rw [pairing_reflected, negative_val, map_neg, root_pairing_self, hrs, hst] at hp
  have hrt : pairingHom r.val t.val = -1 := by omega
  refine ⟨hrt, Subtype.ext ?_⟩
  have hv := congrArg Subtype.val ht
  change t.val - pairingHom s.val t.val • s.val = (negative r).val at hv
  rw [hst, neg_one_zsmul, sub_neg_eq_add, negative_val] at hv
  change t.val - pairingHom r.val t.val • r.val = (negative s).val
  rw [hrt, neg_one_zsmul, sub_neg_eq_add, negative_val]
  have hz : t.val + s.val + r.val = 0 := by rw [hv, neg_add_cancel]
  calc
    t.val + r.val = (t.val + s.val + r.val) - s.val := by abel
    _ = -s.val := by rw [hz, zero_sub]

variable (k : Type*) [CommRing k]

theorem adjacent_divided_cartan (i j l : Fin 8)
    (hij : i ≠ j) (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (dividedSquareK k i).mulVecLin ((raisingK k j).mulVecLin (cartanVector k l)) +
      (raisingK k j).mulVecLin ((dividedSquareK k i).mulVecLin (cartanVector k l)) =
      (raisingK k i).mulVecLin ((raisingK k j).mulVecLin
        ((raisingK k i).mulVecLin (cartanVector k l))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hp : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot j) (basisRoot i)).val = 1 := by
    rw [pairing_reflected, root_pairing_self, hji, hc]
    norm_num
  have hn : reflectionPerm (basisRoot j) (basisRoot i) ≠ negative (basisRoot i) := by
    intro h
    have he := (pairing_neg_two_iff (basisRoot i) _).mpr h
    omega
  rw [raising_cartan, map_zsmul, dividedSquare_root_zero k i _
    (simple_ne_negative j i hij.symm), smul_zero, dividedSquare_cartan, map_zero,
    zero_add, raising_cartan, map_zsmul, raising_root_reflection k j _ hji,
    map_zsmul, raising_root_zero k i _ hn (by omega), smul_zero]

theorem adjacent_divided_negative_left (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (dividedSquareK k i).mulVecLin
        ((raisingK k j).mulVecLin (rootVector k (negative (basisRoot i)))) +
      (raisingK k j).mulVecLin
        ((dividedSquareK k i).mulVecLin (rootVector k (negative (basisRoot i)))) =
      (raisingK k i).mulVecLin ((raisingK k j).mulVecLin
        ((raisingK k i).mulVecLin (rootVector k (negative (basisRoot i))))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hn : negative (basisRoot i) ≠ negative (basisRoot j) := by
    intro h
    exact simple_ne i j hij (TypeA4PairOppositeRootParametersR21.negative_involutive.injective h)
  have hp : pairingHom (basisRoot j).val (negative (basisRoot i)).val ≠ -1 := by
    rw [negative_val, map_neg, hji]
    norm_num
  have hC : CartanMatrix.E₈ j i = -1 := by
    simpa only [basisRoot, pairingHom_basis] using hji
  rw [raising_root_zero k j _ hn hp, map_zero, zero_add, dividedSquare_negative,
    raising_negative, raising_cartan, hC]
  norm_num only [abs_neg, abs_one, one_zsmul]
  rw [raising_root_reflection k j _ hji, raising_root_reflection k i _ hc,
    adjacent_reflection_swap _ _ hc]

theorem adjacent_divided_root (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root)
    (hsi : s ≠ negative (basisRoot i)) :
    (dividedSquareK k i).mulVecLin ((raisingK k j).mulVecLin (rootVector k s)) +
      (raisingK k j).mulVecLin ((dividedSquareK k i).mulVecLin (rootVector k s)) =
      (raisingK k i).mulVecLin ((raisingK k j).mulVecLin
        ((raisingK k i).mulVecLin (rootVector k s))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  rw [dividedSquare_root_zero k i s hsi, map_zero, add_zero]
  by_cases hsj : s = negative (basisRoot j)
  · subst s
    have hp : pairingHom (basisRoot i).val (negative (basisRoot j)).val ≠ -1 := by
      rw [negative_val, map_neg, hc]
      norm_num
    rw [raising_negative, dividedSquare_cartan, raising_root_zero k i _ hsi hp,
      map_zero, map_zero]
  · by_cases hi : pairingHom (basisRoot i).val s.val = -1
    · by_cases ht : reflectionPerm (basisRoot i) s = negative (basisRoot j)
      · obtain ⟨hj, hu⟩ := adjacent_raise_to_negative (basisRoot j) (basisRoot i) s hji hi ht
        have hC : CartanMatrix.E₈ i j = -1 := by
          simpa only [basisRoot, pairingHom_basis] using hc
        rw [raising_root_reflection k j s hj, hu, dividedSquare_negative,
          raising_root_reflection k i s hi, ht, raising_negative, raising_cartan, hC]
        norm_num only [abs_neg, abs_one, one_zsmul]
      · have hl : (dividedSquareK k i).mulVecLin
            ((raisingK k j).mulVecLin (rootVector k s)) = 0 := by
          by_cases hj : pairingHom (basisRoot j).val s.val = -1
          · have hu : reflectionPerm (basisRoot j) s ≠ negative (basisRoot i) := by
              intro he
              exact ht (adjacent_raise_to_negative (basisRoot i) (basisRoot j) s hc hj he).2
            rw [raising_root_reflection k j s hj, dividedSquare_root_zero k i _ hu]
          · rw [raising_root_zero k j s hsj hj, map_zero]
        rw [hl, raising_root_reflection k i s hi]
        by_cases hj : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val = -1
        · have hp : pairingHom (basisRoot i).val
              (reflectionPerm (basisRoot j) (reflectionPerm (basisRoot i) s)).val = 0 := by
            rw [pairing_reflected, hj, hc, pairing_reflected, hi, root_pairing_self]
            norm_num
          have hn : reflectionPerm (basisRoot j) (reflectionPerm (basisRoot i) s) ≠
              negative (basisRoot i) := by
            intro he
            have hb := (pairing_neg_two_iff (basisRoot i) _).mpr he
            omega
          rw [raising_root_reflection k j _ hj, raising_root_zero k i _ hn (by omega)]
        · rw [raising_root_zero k j _ ht hj, map_zero]
    · have hl : (dividedSquareK k i).mulVecLin
          ((raisingK k j).mulVecLin (rootVector k s)) = 0 := by
        by_cases hj : pairingHom (basisRoot j).val s.val = -1
        · have hu : reflectionPerm (basisRoot j) s ≠ negative (basisRoot i) := by
            intro he
            exact hi (adjacent_raise_to_negative (basisRoot i) (basisRoot j) s hc hj he).1
          rw [raising_root_reflection k j s hj, dividedSquare_root_zero k i _ hu]
        · rw [raising_root_zero k j s hsj hj, map_zero]
      rw [hl, raising_root_zero k i s hsi hi, map_zero, map_zero]

theorem adjacent_divided_serre (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    dividedSquareK k i * raisingK k j + raisingK k j * dividedSquareK k i =
      raisingK k i * raisingK k j * raisingK k i := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  rcases a with l | s
  · exact adjacent_divided_cartan k i j l hij hc
  · by_cases hsi : s = negative (basisRoot i)
    · subst s
      exact adjacent_divided_negative_left k i j hij hc
    · exact adjacent_divided_root k i j hij hc s hsi

end Feit.TypeA4PairAdjacentDividedSerreR22
