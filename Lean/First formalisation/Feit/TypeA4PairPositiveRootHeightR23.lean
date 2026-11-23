import Feit.TypeA4PairRootParametersR21

/-! The original simple positive root matrices strictly raise the sum of
the coordinates in the original integral root basis. The Cartan labels have
height zero. These support identities use no global root presentation. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveRootHeightR23
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairRootStringsR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21

attribute [local instance] rootFintype

def latticeHeight : glued →ₗ[ℤ] ℤ := rootBasis.sumCoords

theorem latticeHeight_basis (i : Fin 8) : latticeHeight (basisRoot i).val = 1 := by
  change rootBasis.sumCoords (rootBasis i) = 1
  exact rootBasis.sumCoords_self_apply i

def height : Index → ℤ
  | .inl _ => 0
  | .inr r => latticeHeight r.val

theorem height_basis (i : Fin 8) : height (.inr (basisRoot i)) = 1 :=
  latticeHeight_basis i

theorem height_negative_basis (i : Fin 8) :
    height (.inr (negative (basisRoot i))) = -1 := by
  change latticeHeight (negative (basisRoot i)).val = -1
  rw [negative_val, map_neg, latticeHeight_basis]

theorem raising_height (i : Fin 8) (a b : Index) (h : raising i a b ≠ 0) :
    height a = height b + 1 := by
  cases a with
  | inl j =>
    cases b with
    | inl l => exact False.elim (h rfl)
    | inr s =>
      have hs : j = i ∧ s = negative (basisRoot i) := by
        by_contra hn
        exact h (by simp only [raising, if_neg hn])
      rw [hs.2, height_negative_basis]
      rfl
  | inr r =>
    cases b with
    | inl j =>
      have hr : r = basisRoot i := by
        by_contra hn
        exact h (by simp only [raising, if_neg hn])
      rw [hr, height_basis]
      rfl
    | inr s =>
      have hr : r.val = (basisRoot i).val + s.val := by
        by_contra hn
        exact h (by simp only [raising, if_neg hn])
      change latticeHeight r.val = latticeHeight s.val + 1
      rw [hr, map_add, latticeHeight_basis]
      omega

theorem dividedSquare_height (i : Fin 8) (a b : Index)
    (h : dividedSquare i a b ≠ 0) : height a = height b + 2 := by
  cases a with
  | inl j => exact False.elim (h rfl)
  | inr r =>
    cases b with
    | inl j => exact False.elim (h rfl)
    | inr s =>
      have hrs : r = basisRoot i ∧ s = negative (basisRoot i) := by
        by_contra hn
        exact h (by simp only [dividedSquare, if_neg hn])
      rw [hrs.1, hrs.2, height_basis, height_negative_basis]
      norm_num

theorem raising_zero_of_height_le (i : Fin 8) (a b : Index)
    (h : height a ≤ height b) : raising i a b = 0 := by
  by_contra hn
  have hh := raising_height i a b hn
  omega

theorem dividedSquare_zero_of_height_le (i : Fin 8) (a b : Index)
    (h : height a ≤ height b) : dividedSquare i a b = 0 := by
  by_contra hn
  have hh := dividedSquare_height i a b hn
  omega

theorem rootHom_entry_of_height_le (k : Type*) [CommRing k]
    (i : Fin 8) (t : k) (a b : Index) (h : height a ≤ height b) :
    (rootHom k i (Multiplicative.ofAdd t)).val a b = (1 : Matrix Index Index k) a b := by
  rw [rootHom_val]
  change (1 : Matrix Index Index k) a b + t * (raising i a b : ℤ) +
    t ^ 2 * (dividedSquare i a b : ℤ) = (1 : Matrix Index Index k) a b
  rw [raising_zero_of_height_le i a b h, dividedSquare_zero_of_height_le i a b h]
  simp only [Int.cast_zero, mul_zero, add_zero]

end Feit.TypeA4PairPositiveRootHeightR23
