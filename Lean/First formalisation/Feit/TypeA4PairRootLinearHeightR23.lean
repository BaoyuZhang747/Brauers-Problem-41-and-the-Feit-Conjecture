import Feit.TypeA4PairPositiveRootHeightR23

/-! Every original simple root matrix has its exact shift for any integral
linear height on the original lattice. The height omitting one simple
coordinate is zero on that root and one on every other simple root. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootLinearHeightR23
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairRootStringsR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21

attribute [local instance] rootFintype

def indexHeight (ell : glued →ₗ[ℤ] ℤ) : Index → ℤ
  | .inl _ => 0
  | .inr r => ell r.val

theorem raising_shift (ell : glued →ₗ[ℤ] ℤ) (i : Fin 8) (a b : Index)
    (h : raising i a b ≠ 0) :
    indexHeight ell a = indexHeight ell b + ell (basisRoot i).val := by
  cases a with
  | inl j =>
    cases b with
    | inl l => exact False.elim (h rfl)
    | inr s =>
      have hs : j = i ∧ s = negative (basisRoot i) := by
        by_contra hn
        exact h (by simp only [raising, if_neg hn])
      rw [hs.2]
      simp only [indexHeight, negative_val, map_neg, neg_add_cancel]
  | inr r =>
    cases b with
    | inl j =>
      have hr : r = basisRoot i := by
        by_contra hn
        exact h (by simp only [raising, if_neg hn])
      rw [hr]
      simp only [indexHeight, zero_add]
    | inr s =>
      have hr : r.val = (basisRoot i).val + s.val := by
        by_contra hn
        exact h (by simp only [raising, if_neg hn])
      change ell r.val = ell s.val + ell (basisRoot i).val
      rw [hr, map_add, add_comm]

theorem dividedSquare_shift (ell : glued →ₗ[ℤ] ℤ) (i : Fin 8) (a b : Index)
    (h : dividedSquare i a b ≠ 0) :
    indexHeight ell a = indexHeight ell b + 2 * ell (basisRoot i).val := by
  cases a with
  | inl j => exact False.elim (h rfl)
  | inr r =>
    cases b with
    | inl j => exact False.elim (h rfl)
    | inr s =>
      have hrs : r = basisRoot i ∧ s = negative (basisRoot i) := by
        by_contra hn
        exact h (by simp only [dividedSquare, if_neg hn])
      rw [hrs.1, hrs.2]
      simp only [indexHeight, negative_val, map_neg]
      omega

variable (k : Type*) [CommRing k]

theorem rootHom_entry_of_zero_shift (ell : glued →ₗ[ℤ] ℤ) (i : Fin 8)
    (hi : ell (basisRoot i).val = 0) (t : k) (a b : Index)
    (hab : indexHeight ell a ≠ indexHeight ell b) :
    (rootHom k i (Multiplicative.ofAdd t)).val a b = 0 := by
  have hE : raising i a b = 0 := by
    by_contra hn
    have hh := raising_shift ell i a b hn
    rw [hi, add_zero] at hh
    exact hab hh
  have hD : dividedSquare i a b = 0 := by
    by_contra hn
    have hh := dividedSquare_shift ell i a b hn
    rw [hi, mul_zero, add_zero] at hh
    exact hab hh
  have hne : a ≠ b := fun he => hab (congrArg (indexHeight ell) he)
  rw [rootHom_val]
  change (1 : Matrix Index Index k) a b + t * (raising i a b : ℤ) +
    t ^ 2 * (dividedSquare i a b : ℤ) = 0
  rw [hE, hD, Matrix.one_apply_ne hne]
  simp only [Int.cast_zero, mul_zero, add_zero]

theorem rootHom_entry_of_positive_shift (ell : glued →ₗ[ℤ] ℤ) (i : Fin 8)
    (hi : 0 < ell (basisRoot i).val) (t : k) (a b : Index)
    (hab : indexHeight ell a ≤ indexHeight ell b) :
    (rootHom k i (Multiplicative.ofAdd t)).val a b = (1 : Matrix Index Index k) a b := by
  have hE : raising i a b = 0 := by
    by_contra hn
    have hh := raising_shift ell i a b hn
    omega
  have hD : dividedSquare i a b = 0 := by
    by_contra hn
    have hh := dividedSquare_shift ell i a b hn
    omega
  rw [rootHom_val]
  change (1 : Matrix Index Index k) a b + t * (raising i a b : ℤ) +
    t ^ 2 * (dividedSquare i a b : ℤ) = (1 : Matrix Index Index k) a b
  rw [hE, hD]
  simp only [Int.cast_zero, mul_zero, add_zero]

def partialHeight (i : Fin 8) : glued →ₗ[ℤ] ℤ :=
  rootBasis.sumCoords - rootBasis.coord i

theorem partialHeight_basis (i j : Fin 8) :
    partialHeight i (basisRoot j).val = if j = i then 0 else 1 := by
  change rootBasis.sumCoords (rootBasis j) - rootBasis.coord i (rootBasis j) = _
  rw [rootBasis.sumCoords_self_apply, rootBasis.coord_apply, rootBasis.repr_self_apply]
  split_ifs <;> norm_num

end Feit.TypeA4PairRootLinearHeightR23
