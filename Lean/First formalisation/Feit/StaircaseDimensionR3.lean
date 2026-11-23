import Feit.StaircaseInductionRestrictionR3

/-! The dimension already used by the actual staircase induction is the
literal triangular number in the manuscript. No second dimension or label
definition is introduced; the calculation starts from its original sum. -/

namespace Feit.StaircaseDimensionR3
open StaircaseInductionRestrictionR3 CenteredUnipotentCharacterValuesR2
open scoped BigOperators

@[simp] theorem dimension_zero : dimension 0 = 0 := by
  simp [dimension]

theorem dimension_succ (a : ℕ) : dimension (a + 1) = a + 1 + dimension a := by
  unfold dimension
  rw [Fin.sum_univ_succ]
  simp only [uniformLengths, one_mul, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
    Nat.succ_sub_succ_eq_sub]

theorem twice_dimension (a : ℕ) : 2 * dimension a = a * (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [dimension_succ]
    nlinarith

theorem dimension_eq (a : ℕ) : dimension a = a * (a + 1) / 2 := by
  have h := twice_dimension a
  omega

theorem dimension_ge (a : ℕ) : a ≤ dimension a := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    rw [dimension_succ]
    omega

theorem dimension_pos {a : ℕ} (ha : 0 < a) : 0 < dimension a :=
  ha.trans_le (dimension_ge a)

theorem dimension_ge_three {a : ℕ} (ha : 2 ≤ a) : 3 ≤ dimension a := by
  have h := twice_dimension a
  nlinarith

theorem staircase_card_eq (a : ℕ) :
    (StaircaseYoungDiagramsR2.staircase a).card = a * (a + 1) / 2 := by
  rw [staircase_card, dimension_eq]

end Feit.StaircaseDimensionR3
