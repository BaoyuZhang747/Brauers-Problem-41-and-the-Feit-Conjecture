import Feit.TypeA4PairPositiveLiftUnitR21
import Mathlib.Algebra.CharP.Two

/-! A bounded full-carrier period for the SAME positive-lift matrix unit.
Every root column is transported up to sign by the actual lattice word.
The fourth power fixes its root index and every Cartan column, hence the
eighth power is identity. In characteristic two the fourth power is identity.
No general-ring fourth-power assertion or finite-group identification is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveLiftUnitPeriodR22
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21 TypeA4PairSignedWeylActionR21
open TypeA4PairCartanSignsR21 TypeA4PairQuarterTurnR20 TypeA4PairPositiveLiftR20
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4QuarterTurnWordCertificateR20
open TypeA4PairPositiveLiftReflectionWordR20 TypeA4PairQuarterTurnUnitR21
open TypeA4PairPositiveLiftUnitR21

attribute [local instance] rootFintype

private theorem signed_comp {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] (f g : V →ₗ[K] V) (x y z : V)
    (hf : f y = z ∨ f y = -z) (hg : g x = y ∨ g x = -y) :
    (f.comp g) x = z ∨ (f.comp g) x = -z := by
  rcases hg with h | h
  · simp only [LinearMap.comp_apply, h]
    exact hf
  · simp only [LinearMap.comp_apply, h, map_neg]
    rcases hf with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])

variable (k : Type*) [CommRing k]

/-- All original root columns, with the chronological word orientation. -/
theorem wordUnit_root_signed (w : List (Fin 8)) (s : Root) :
    ∃ t : Root, t.val = wordAction w s.val ∧
      ((wordUnit k w).val.mulVecLin (rootVector k s) = rootVector k t ∨
       (wordUnit k w).val.mulVecLin (rootVector k s) = -rootVector k t) := by
  induction w generalizing s with
  | nil =>
    refine ⟨s, rfl, Or.inl ?_⟩
    simp only [wordUnit_nil, Units.val_one, Matrix.mulVecLin_one, LinearMap.id_apply]
  | cons i w ih =>
    obtain ⟨t, ht, hs⟩ := ih (reflectionPerm (basisRoot i) s)
    refine ⟨t, ?_, ?_⟩
    · calc
        t.val = wordAction w (reflectionPerm (basisRoot i) s).val := ht
        _ = wordAction (i :: w) s.val := by
          simp only [wordAction_cons, LinearEquiv.mul_apply]
          rfl
    · have hi : (simpleUnit k i).val.mulVecLin (rootVector k s) =
          rootVector k (reflectionPerm (basisRoot i) s) ∨
          (simpleUnit k i).val.mulVecLin (rootVector k s) =
            -rootVector k (reflectionPerm (basisRoot i) s) := by
        simp only [simpleUnit_root]
        split_ifs <;> simp
      simp only [wordUnit_cons, Units.val_mul, Matrix.mulVecLin_mul]
      exact signed_comp _ _ _ _ _ hs hi

/-- The same Q times reversal unit transports every root by the positive lift. -/
theorem positiveLiftUnit_root_signed (s : Root) :
    ∃ t : Root, t.val = gluedPositiveLift s.val ∧
      ((positiveLiftUnit k).val.mulVecLin (rootVector k s) = rootVector k t ∨
       (positiveLiftUnit k).val.mulVecLin (rootVector k s) = -rootVector k t) := by
  obtain ⟨t, ht, hs⟩ := wordUnit_root_signed k reversalWord s
  obtain ⟨v, hv, hvsign⟩ := wordUnit_root_signed k reflectionWord t
  refine ⟨v, ?_, ?_⟩
  · have h := congrArg (fun e : glued ≃ₗ[ℤ] glued => e s.val)
      gluedPositiveLift_eq_word
    change gluedPositiveLift s.val = gluedQuarterTurn (wordAction reversalWord s.val) at h
    calc
      v.val = wordAction reflectionWord t.val := hv
      _ = gluedQuarterTurn t.val := wordAction_reflectionWord _
      _ = gluedQuarterTurn (wordAction reversalWord s.val) := congrArg gluedQuarterTurn ht
      _ = gluedPositiveLift s.val := h.symm
  · simp only [positiveLiftUnit, quarterTurnUnit, Units.val_mul, Matrix.mulVecLin_mul]
    exact signed_comp _ _ _ _ _ hvsign hs

theorem positiveLiftUnit_pow_root_signed (n : ℕ) (s : Root) :
    ∃ t : Root, t.val = (gluedPositiveLift.toEquiv ^ n) s.val ∧
      ((positiveLiftUnit k ^ n).val.mulVecLin (rootVector k s) = rootVector k t ∨
       (positiveLiftUnit k ^ n).val.mulVecLin (rootVector k s) = -rootVector k t) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, rfl, Or.inl ?_⟩
    simp only [pow_zero, Units.val_one, Matrix.mulVecLin_one, LinearMap.id_apply]
  | succ n ih =>
    obtain ⟨t, ht, hs⟩ := positiveLiftUnit_root_signed k s
    obtain ⟨v, hv, hvsign⟩ := ih t
    refine ⟨v, ?_, ?_⟩
    · calc
        v.val = (gluedPositiveLift.toEquiv ^ n) t.val := hv
        _ = (gluedPositiveLift.toEquiv ^ n) (gluedPositiveLift s.val) :=
          congrArg (gluedPositiveLift.toEquiv ^ n) ht
        _ = (gluedPositiveLift.toEquiv ^ (n + 1)) s.val := rfl
    · simp only [pow_succ, Units.val_mul, Matrix.mulVecLin_mul]
      exact signed_comp _ _ _ _ _ hvsign hs

/-- No cancellation of the fourth-power sign is asserted over a general ring. -/
theorem positiveLiftUnit_fourth_root_signed (s : Root) :
    (positiveLiftUnit k ^ 4).val.mulVecLin (rootVector k s) = rootVector k s ∨
    (positiveLiftUnit k ^ 4).val.mulVecLin (rootVector k s) = -rootVector k s := by
  obtain ⟨t, ht, hs⟩ := positiveLiftUnit_pow_root_signed k 4 s
  rw [gluedPositiveLift_four] at ht
  have he : t = s := Subtype.ext ht
  subst t
  exact hs

theorem positiveLiftUnit_pow_cartanRealization (n : ℕ) (x : glued) :
    (positiveLiftUnit k ^ n).val.mulVecLin (cartanRealization k x) =
      cartanRealization k ((gluedPositiveLift.toEquiv ^ n) x) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Units.val_one, Matrix.mulVecLin_one, LinearMap.id_apply]
    rfl
  | succ n ih =>
    simp only [pow_succ, Units.val_mul, Matrix.mulVecLin_mul,
      LinearMap.comp_apply, positiveLiftUnit_cartanRealization, ih]
    rfl

theorem positiveLiftUnit_fourth_cartan (j : Fin 8) :
    (positiveLiftUnit k ^ 4).val.mulVecLin (cartanVector k j) = cartanVector k j := by
  have h := positiveLiftUnit_pow_cartanRealization k 4 (rootBasis j)
  rw [gluedPositiveLift_four] at h
  change (positiveLiftUnit k ^ 4).val.mulVecLin (cartanRealization k (rootBasis j)) =
    cartanRealization k (rootBasis j) at h
  simp only [cartanRealization_basis] at h
  calc
    _ = (positiveLiftUnit k ^ 4).val.mulVecLin
        (cartanSign j • signedCartanVector k j) :=
      congrArg (positiveLiftUnit k ^ 4).val.mulVecLin
        (cartanSign_signedCartanVector k j).symm
    _ = cartanSign j • (positiveLiftUnit k ^ 4).val.mulVecLin
        (signedCartanVector k j) := map_zsmul _ _ _
    _ = cartanVector k j := by rw [h, cartanSign_signedCartanVector]

theorem positiveLiftUnit_eighth_root (s : Root) :
    (positiveLiftUnit k ^ 8).val.mulVecLin (rootVector k s) = rootVector k s := by
  change (positiveLiftUnit k ^ (4 + 4)).val.mulVecLin (rootVector k s) = rootVector k s
  rw [pow_add, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rcases positiveLiftUnit_fourth_root_signed k s with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

theorem positiveLiftUnit_eighth_cartan (j : Fin 8) :
    (positiveLiftUnit k ^ 8).val.mulVecLin (cartanVector k j) = cartanVector k j := by
  change (positiveLiftUnit k ^ (4 + 4)).val.mulVecLin (cartanVector k j) = cartanVector k j
  rw [pow_add, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply,
    positiveLiftUnit_fourth_cartan, positiveLiftUnit_fourth_cartan]

/-- Full matrix equality, using every Cartan and every original root column. -/
theorem positiveLiftUnit_pow_eight : positiveLiftUnit k ^ 8 = 1 := by
  apply Units.ext
  change (positiveLiftUnit k ^ 8).val = (1 : Matrix Index Index k)
  apply Matrix.ext_of_mulVec_single
  intro a
  rcases a with j | s
  · simpa only [cartanVector, Matrix.mulVecLin_apply, Matrix.one_mulVec] using
      positiveLiftUnit_eighth_cartan k j
  · simpa only [rootVector, Matrix.mulVecLin_apply, Matrix.one_mulVec] using
      positiveLiftUnit_eighth_root k s

theorem positiveLiftUnit_fourth_root_charTwo [CharP k 2] (s : Root) :
    (positiveLiftUnit k ^ 4).val.mulVecLin (rootVector k s) = rootVector k s := by
  rcases positiveLiftUnit_fourth_root_signed k s with h | h
  · exact h
  · exact h.trans (funext fun a => CharTwo.neg_eq (rootVector k s a))

theorem positiveLiftUnit_pow_four_charTwo [CharP k 2] : positiveLiftUnit k ^ 4 = 1 := by
  apply Units.ext
  change (positiveLiftUnit k ^ 4).val = (1 : Matrix Index Index k)
  apply Matrix.ext_of_mulVec_single
  intro a
  rcases a with j | s
  · simpa only [cartanVector, Matrix.mulVecLin_apply, Matrix.one_mulVec] using
      positiveLiftUnit_fourth_cartan k j
  · simpa only [rootVector, Matrix.mulVecLin_apply, Matrix.one_mulVec] using
      positiveLiftUnit_fourth_root_charTwo k s

end Feit.TypeA4PairPositiveLiftUnitPeriodR22
