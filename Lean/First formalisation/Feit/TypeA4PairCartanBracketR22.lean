import Feit.TypeA4PairMixedRootColumnsR22

/-! The SAME raising/lowering commutator is the actual Cartan weight matrix.
Its five root-string cases give the integer pairing as eigenvalue over any
commutative ring, and its action on all original Cartan columns is zero. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCartanBracketR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneStringsR21 TypeA4PairRootColumnsR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairLoweringColumnsR21
open TypeA4PairMixedRootColumnsR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def cartanBracket (i : Fin 8) : Matrix Index Index k :=
  raisingK k i * loweringK k i - loweringK k i * raisingK k i

theorem cartanBracket_apply (i : Fin 8) (v : Index → k) :
    (cartanBracket k i).mulVecLin v =
      (raisingK k i).mulVecLin ((loweringK k i).mulVecLin v) -
        (loweringK k i).mulVecLin ((raisingK k i).mulVecLin v) := by
  simp only [Matrix.mulVecLin_apply, cartanBracket, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]

theorem cartanBracket_cartan (i j : Fin 8) :
    (cartanBracket k i).mulVecLin (cartanVector k j) = 0 := by
  rw [cartanBracket_apply, lowering_cartan, map_zsmul, raising_negative,
    raising_cartan, map_zsmul, lowering_positive, sub_self]

theorem cartanBracket_root (i : Fin 8) (s : Root) :
    (cartanBracket k i).mulVecLin (rootVector k s) =
      pairingHom (basisRoot i).val s.val • rootVector k s := by
  have hback (r : Root) : reflectionPerm (basisRoot i) (reflectionPerm (basisRoot i) r) = r :=
    Subtype.ext (reflection_involutive (basisRoot i).val (basisRoot i).property r.val)
  have hreflection (r : Root) :
      pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) r).val =
        -pairingHom (basisRoot i).val r.val :=
    pairingHom_reflection (basisRoot i).val r.val (basisRoot i).property
  rw [cartanBracket_apply]
  rcases pairing_cases (basisRoot i) s with hp | hp | hp | hp | hp
  · have hs := (pairing_neg_two_iff (basisRoot i) s).mp hp
    rw [hp, hs, lowering_negative, map_zero, raising_negative, lowering_own_cartan]
    simp only [zero_sub, neg_smul]
  · have hspos : s ≠ basisRoot i := by
      intro h; have := (pairing_two_iff (basisRoot i) s).mpr h; omega
    have ht : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) s).val = 1 := by
      rw [hreflection, hp]; norm_num
    rw [hp, lowering_root_zero k i s hspos (by omega), map_zero,
      raising_root_reflection k i s hp, lowering_root_reflection k i _ ht, hback]
    simp only [zero_sub, neg_one_zsmul]
  · have hspos : s ≠ basisRoot i := by
      intro h; have := (pairing_two_iff (basisRoot i) s).mpr h; omega
    have hsneg : s ≠ negative (basisRoot i) := by
      intro h; have := (pairing_neg_two_iff (basisRoot i) s).mpr h; omega
    rw [hp, lowering_root_zero k i s hspos (by omega), raising_root_zero k i s hsneg (by omega),
      map_zero, map_zero, sub_self, zero_zsmul]
  · have hsneg : s ≠ negative (basisRoot i) := by
      intro h; have := (pairing_neg_two_iff (basisRoot i) s).mpr h; omega
    have ht : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) s).val = -1 := by
      rw [hreflection, hp]
    rw [hp, lowering_root_reflection k i s hp, raising_root_reflection k i _ ht, hback,
      raising_root_zero k i s hsneg (by omega), map_zero, sub_zero, one_zsmul]
  · have hs := (pairing_two_iff (basisRoot i) s).mp hp
    rw [hp, hs, lowering_positive, raising_own_cartan, raising_positive, map_zero, sub_zero]

theorem cartanBracket_eq_diagonal (i : Fin 8) :
    cartanBracket k i = Matrix.diagonal (fun a : Index =>
      match a with | .inl _ => 0 | .inr s => (pairingHom (basisRoot i).val s.val : k)) := by
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [Matrix.diagonal_mulVec_single]
  rcases a with j | r
  · change (cartanBracket k i).mulVecLin (cartanVector k j) = Pi.single (.inl j) ((0 : k) * 1)
    rw [cartanBracket_cartan, zero_mul]
    ext (l | s) <;> simp [cartanVector, Pi.single_apply]
  · change (cartanBracket k i).mulVecLin (rootVector k r) =
      Pi.single (.inr r) ((pairingHom (basisRoot i).val r.val : k) * 1)
    rw [cartanBracket_root, mul_one]
    ext (j | s)
    · simp [rootVector, Pi.single_apply]
    · by_cases h : r = s
      · subst s; simp [rootVector, Pi.single_apply, zsmul_eq_mul]
      · simp [rootVector, Pi.single_apply, h]

end Feit.TypeA4PairCartanBracketR22
