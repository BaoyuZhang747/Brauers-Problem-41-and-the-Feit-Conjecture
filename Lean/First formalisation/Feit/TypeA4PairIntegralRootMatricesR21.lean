import Feit.TypeA4PairRootStringsR21
import Feit.TypeA4PairRootFiniteR21

/-! Literal integral raising matrices on the original eight Cartan labels
and norm-two roots. The divided square is an integer matrix; no inversion
of two, sign-compatibility input or finite-group comparison is used. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21

def rootFintype : Fintype Root :=
  @Fintype.ofFinite Root TypeA4PairRootFiniteR21.finite_root

attribute [local instance] rootFintype

abbrev Index := Fin 8 ⊕ Root
abbrev IntegralMatrix := Matrix Index Index ℤ

def raising (i : Fin 8) : IntegralMatrix := by
  classical
  exact fun
    | .inl _, .inl _ => 0
    | .inl j, .inr s => if j = i ∧ s = negative (basisRoot i) then 1 else 0
    | .inr r, .inl j => if r = basisRoot i then |CartanMatrix.E₈ i j| else 0
    | .inr r, .inr s => if r.val = (basisRoot i).val + s.val then 1 else 0

def dividedSquare (i : Fin 8) : IntegralMatrix := by
  classical
  exact fun
    | .inr r, .inr s => if r = basisRoot i ∧ s = negative (basisRoot i) then 1 else 0
    | _, _ => 0

theorem raising_exceptional (i : Fin 8) :
    raising i (.inl i) (.inr (negative (basisRoot i))) = 1 := by
  simp [raising]

theorem raising_chain_product_zero (i : Fin 8) (r s t : Root) :
    (if r.val = (basisRoot i).val + t.val then (1 : ℤ) else 0) *
      (if t.val = (basisRoot i).val + s.val then 1 else 0) = 0 := by
  classical
  by_cases hrt : r.val = (basisRoot i).val + t.val
  · by_cases hts : t.val = (basisRoot i).val + s.val
    · exact False.elim (no_two_raising_steps (basisRoot i) s t r hts hrt)
    · simp only [if_neg hts, mul_zero]
  · simp only [if_neg hrt, zero_mul]

theorem raising_square (i : Fin 8) : raising i * raising i = (2 : ℤ) • dividedSquare i := by
  classical
  ext (j | r) (k | s)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare,
      ite_and, negative_ne, (negative_ne (basisRoot i)).symm]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare, ite_and]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t = negative (basisRoot i)
    · subst t
      simp [no_shift_to_negative]
    · simp [ht]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare,
      ite_and, root_not_double]
  · have hz : (∑ t : Root,
        (if r.val = (basisRoot i).val + t.val then (1 : ℤ) else 0) *
          (if t.val = (basisRoot i).val + s.val then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      exact raising_chain_product_zero i r s t
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare,
      Matrix.smul_apply, smul_eq_mul]
    rw [hz]
    by_cases hr : r = basisRoot i <;>
      by_cases hs : s = negative (basisRoot i) <;>
        simp [hr, hs, ite_and, mul_ite, ite_mul]

theorem raising_dividedSquare (i : Fin 8) : raising i * dividedSquare i = 0 := by
  classical
  ext (j | r) (k | s)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare,
      ite_and, negative_ne, (negative_ne (basisRoot i)).symm]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare,
      ite_and, root_not_double]

theorem dividedSquare_raising (i : Fin 8) : dividedSquare i * raising i = 0 := by
  classical
  ext (j | r) (k | s)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare,
      ite_and, negative_ne, (negative_ne (basisRoot i)).symm]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, raising, dividedSquare, ite_and]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t = negative (basisRoot i)
    · subst t
      simp [no_shift_to_negative]
    · simp [ht]

theorem dividedSquare_square (i : Fin 8) : dividedSquare i * dividedSquare i = 0 := by
  classical
  ext (j | r) (k | s) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, dividedSquare,
      ite_and, negative_ne, (negative_ne (basisRoot i)).symm]

theorem raising_cube (i : Fin 8) : raising i ^ 3 = 0 := by
  rw [pow_succ, pow_two, raising_square, smul_mul_assoc, dividedSquare_raising, smul_zero]

end Feit.TypeA4PairIntegralRootMatricesR21
