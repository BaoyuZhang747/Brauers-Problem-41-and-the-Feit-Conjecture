import Feit.TypeA4PairPositiveLiftUnitPeriodR22
import Feit.TypeA4PairNegativeGeneratedHeightR23

/-! Actual signed columns of the SAME quarter-turn unit squared and its inverse.
They force opposite-height matrix support without an order or sign-character
premise. The positive lift is not substituted for this quarter-turn square. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairQuarterSquareHeightR23
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairRootStringsR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairCartanSignsR21 TypeA4PairQuarterTurnR20
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4QuarterTurnWordCertificateR20
open TypeA4PairQuarterTurnUnitR21 TypeA4PairPositiveLiftUnitPeriodR22
open TypeA4PairPositiveRootHeightR23 TypeA4PairNegativeGeneratedHeightR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem quarterSquare_root_signed (s : Root) :
    (quarterTurnUnit k ^ 2).val.mulVecLin (rootVector k s) =
        rootVector k (negative s) ∨
      (quarterTurnUnit k ^ 2).val.mulVecLin (rootVector k s) =
        -rootVector k (negative s) := by
  obtain ⟨t, ht, hs⟩ := wordUnit_root_signed k reflectionWord s
  obtain ⟨v, hv, hvsign⟩ := wordUnit_root_signed k reflectionWord t
  rw [wordAction_reflectionWord] at ht hv
  have he : v = negative s := by
    apply Subtype.ext
    rw [negative_val, hv, ht, gluedQuarterTurn_twice]
  subst v
  change (quarterTurnUnit k).val.mulVecLin (rootVector k s) = rootVector k t ∨
    (quarterTurnUnit k).val.mulVecLin (rootVector k s) = -rootVector k t at hs
  change (quarterTurnUnit k).val.mulVecLin (rootVector k t) =
      rootVector k (negative s) ∨
    (quarterTurnUnit k).val.mulVecLin (rootVector k t) =
      -rootVector k (negative s) at hvsign
  rw [pow_two, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rcases hs with hs | hs
  · rw [hs]
    exact hvsign
  · rw [hs, map_neg]
    rcases hvsign with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])

theorem quarterSquare_cartanRealization (x : glued) :
    (quarterTurnUnit k ^ 2).val.mulVecLin (cartanRealization k x) =
      -cartanRealization k x := by
  rw [pow_two, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply,
    quarterTurnUnit_cartanRealization, quarterTurnUnit_cartanRealization,
    gluedQuarterTurn_twice, map_neg]

theorem quarterSquare_cartan (i : Fin 8) :
    (quarterTurnUnit k ^ 2).val.mulVecLin (cartanVector k i) =
      -cartanVector k i := by
  have h := quarterSquare_cartanRealization k (rootBasis i)
  simp only [cartanRealization_basis] at h
  calc
    _ = (quarterTurnUnit k ^ 2).val.mulVecLin
        (cartanSign i • signedCartanVector k i) :=
      congrArg (quarterTurnUnit k ^ 2).val.mulVecLin
        (cartanSign_signedCartanVector k i).symm
    _ = cartanSign i • (quarterTurnUnit k ^ 2).val.mulVecLin
        (signedCartanVector k i) := map_zsmul _ _ _
    _ = -cartanVector k i := by
      rw [h, smul_neg, cartanSign_signedCartanVector]

theorem quarterSquare_single_signed (b : Index) :
    (quarterTurnUnit k ^ 2).val.mulVecLin (Pi.single b 1) =
        Pi.single (indexNegation b) 1 ∨
      (quarterTurnUnit k ^ 2).val.mulVecLin (Pi.single b 1) =
        -Pi.single (indexNegation b) 1 := by
  cases b with
  | inl i => exact Or.inr (quarterSquare_cartan k i)
  | inr s => exact quarterSquare_root_signed k s

theorem inverse_signed (u : (Matrix Index Index k)ˣ) (x y : Index → k)
    (h : u.val.mulVecLin x = y ∨ u.val.mulVecLin x = -y) :
    (u⁻¹).val.mulVecLin y = x ∨ (u⁻¹).val.mulVecLin y = -x := by
  have hb : (u⁻¹).val.mulVecLin (u.val.mulVecLin x) = x := by
    change ((u⁻¹).val.mulVecLin.comp u.val.mulVecLin) x = x
    rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mulVecLin_one, LinearMap.id_apply]
  rcases h with h | h
  · exact Or.inl (by rw [← h]; exact hb)
  · apply Or.inr
    have he : x = -(u⁻¹).val.mulVecLin y := by
      rw [← hb, h, map_neg]
    simpa only [neg_neg] using (congrArg Neg.neg he).symm

theorem quarterSquare_inv_single_signed (b : Index) :
    ((quarterTurnUnit k ^ 2)⁻¹).val.mulVecLin (Pi.single b 1) =
        Pi.single (indexNegation.symm b) 1 ∨
      ((quarterTurnUnit k ^ 2)⁻¹).val.mulVecLin (Pi.single b 1) =
        -Pi.single (indexNegation.symm b) 1 := by
  have h := quarterSquare_single_signed k (indexNegation.symm b)
  rw [indexNegation.apply_symm_apply] at h
  exact inverse_signed k (quarterTurnUnit k ^ 2) _ _ h

theorem quarterSquare_entry_eq_zero (a b : Index)
    (h : height a ≠ -height b) : (quarterTurnUnit k ^ 2).val a b = 0 := by
  have hn : a ≠ indexNegation b := by
    intro he
    apply h
    rw [he]
    change height (indexNegation.symm b) = -height b
    exact height_indexNegation_symm b
  rcases quarterSquare_single_signed k b with he | he
  · have hv := congrFun he a
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.single_apply, if_neg hn] using hv
  · have hv := congrFun he a
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.neg_apply, Pi.single_apply, if_neg hn, neg_zero] using hv

theorem quarterSquare_inv_entry_eq_zero (a b : Index)
    (h : height a ≠ -height b) : ((quarterTurnUnit k ^ 2)⁻¹).val a b = 0 := by
  have hn : a ≠ indexNegation.symm b := by
    intro he
    apply h
    rw [he, height_indexNegation_symm]
  rcases quarterSquare_inv_single_signed k b with he | he
  · have hv := congrFun he a
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.single_apply, if_neg hn] using hv
  · have hv := congrFun he a
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.neg_apply, Pi.single_apply, if_neg hn, neg_zero] using hv

end Feit.TypeA4PairQuarterSquareHeightR23
