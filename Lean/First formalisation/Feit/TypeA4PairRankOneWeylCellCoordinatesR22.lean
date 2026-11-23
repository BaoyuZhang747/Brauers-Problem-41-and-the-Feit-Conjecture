import Feit.TypeA4PairRankOneCellCoordinatesR22

/-! The second literal rank-one cell N(a)X(s), on the same adjacent
ordinary two-string. Its entries determine both parameters and separate
it from Y(t)H(a)X(s), without a supplied rank-one group identification. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneWeylCellCoordinatesR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairSignedWeylActionR21 TypeA4PairCorootTorusR21
open TypeA4PairRootColumnsR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRankOneCellCoordinatesR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def weylCell (i : Fin 8) (a : kˣ) (s : k) : (Matrix Index Index k)ˣ :=
  rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd s)

theorem rankOneUnit_eq_coroot_mul_simple (i : Fin 8) (a : kˣ) :
    rankOneUnit k i a = corootUnit k (basisRoot i) a * simpleUnit k i := by
  have h := congrArg (fun u : (Matrix Index Index k)ˣ => u * simpleUnit k i)
    (rankOneUnit_factorization k i a)
  rw [rankOneUnit_negOne] at h
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

theorem weylCell_upper_column (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : kˣ) (s : k) :
    (weylCell k i a s).val.mulVecLin
        (rootVector k (reflectionPerm (basisRoot i) (basisRoot j))) =
      (-(a⁻¹).val) • rootVector k (basisRoot j) := by
  have hx := (ordinary_actions k i j hc s 0).2.1
  have hn := (simpleUnit_ordinary k i (basisRoot j) hc).2
  simp only [weylCell, rankOneUnit_eq_coroot_mul_simple, Units.val_mul,
    Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rw [hx, hn, map_neg, corootUnit_rootVector, hc]
  simp only [zpow_neg_one, neg_smul]

theorem weylCell_lower_column (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : kˣ) (s : k) :
    (weylCell k i a s).val.mulVecLin (rootVector k (basisRoot j)) =
      a.val • rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) +
        (-(s * (a⁻¹).val)) • rootVector k (basisRoot j) := by
  have hx := (ordinary_actions k i j hc s 0).1
  have hn := simpleUnit_ordinary k i (basisRoot j) hc
  have hp : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot i) (basisRoot j)).val = 1 := by
    rw [pairing_reflection, hc]
    norm_num
  simp only [weylCell, rankOneUnit_eq_coroot_mul_simple, Units.val_mul,
    Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rw [hx, map_add, map_smul, hn.1, hn.2, map_add, map_smul, map_neg,
    corootUnit_rootVector, corootUnit_rootVector, hp, hc]
  simp only [zpow_one, zpow_neg_one]
  module

theorem weylCell_zero_entry (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : kˣ) (s : k) :
    (weylCell k i a s).val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
      (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = 0 := by
  have hn := reflected_ne i j hc
  have h := congrArg (fun v : Index → k => v (.inr (reflectionPerm (basisRoot i) (basisRoot j))))
    (weylCell_upper_column k i j hc a s)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply, hn, hn.symm] using h

theorem weylCell_neg_inv_entry (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : kˣ) (s : k) :
    (weylCell k i a s).val (.inr (basisRoot j))
      (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = -(a⁻¹).val := by
  have h := congrArg (fun v : Index → k => v (.inr (basisRoot j)))
    (weylCell_upper_column k i j hc a s)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply] using h

theorem weylCell_a_entry (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : kˣ) (s : k) :
    (weylCell k i a s).val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
      (.inr (basisRoot j)) = a.val := by
  have hn := reflected_ne i j hc
  have h := congrArg (fun v : Index → k => v (.inr (reflectionPerm (basisRoot i) (basisRoot j))))
    (weylCell_lower_column k i j hc a s)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply, hn, hn.symm] using h

theorem weylCell_neg_s_inv_entry (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : kˣ) (s : k) :
    (weylCell k i a s).val (.inr (basisRoot j)) (.inr (basisRoot j)) =
      -(s * (a⁻¹).val) := by
  have hn := reflected_ne i j hc
  have h := congrArg (fun v : Index → k => v (.inr (basisRoot j)))
    (weylCell_lower_column k i j hc a s)
  simpa [Matrix.mulVecLin_apply, rootVector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.single_apply, hn, hn.symm] using h

theorem weylCell_eq_iff (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a a' : kˣ) (s s' : k) :
    weylCell k i a s = weylCell k i a' s' ↔ a = a' ∧ s = s' := by
  constructor
  · intro he
    have ha := congrArg (fun u : (Matrix Index Index k)ˣ =>
      u.val (.inr (reflectionPerm (basisRoot i) (basisRoot j))) (.inr (basisRoot j))) he
    rw [weylCell_a_entry k i j hc, weylCell_a_entry k i j hc] at ha
    have haa : a = a' := Units.ext ha
    subst a'
    have hs := congrArg (fun u : (Matrix Index Index k)ˣ =>
      u.val (.inr (basisRoot j)) (.inr (basisRoot j))) he
    rw [weylCell_neg_s_inv_entry k i j hc, weylCell_neg_s_inv_entry k i j hc] at hs
    have hss : s = s' := by
      have h := congrArg (fun x : k => -(x * a.val)) hs
      simpa only [neg_mul, neg_neg, mul_assoc, Units.inv_mul, mul_one] using h
    exact ⟨rfl, hss⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem cell_ne_weylCell [Nontrivial k] (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s : k) (a : kˣ) (t : k) (b : kˣ) (u : k) :
    cell k i s a t ≠ weylCell k i b u := by
  intro he
  have h := congrArg (fun v : (Matrix Index Index k)ˣ =>
    v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
      (.inr (reflectionPerm (basisRoot i) (basisRoot j)))) he
  rw [cell_a_entry k i j hc, weylCell_zero_entry k i j hc] at h
  exact a.ne_zero h

end Feit.TypeA4PairRankOneWeylCellCoordinatesR22
