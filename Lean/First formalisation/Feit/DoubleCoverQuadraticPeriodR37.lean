import Feit.Conductor

/-! Field membership from a precise finite quadratic-period identity.
The published period identity for13 or17 is an explicit cited input;
the field containment needed by the cover argument is derived here. -/
noncomputable section
namespace Feit.DoubleCoverQuadraticPeriodR37
open scoped BigOperators

theorem adjoin_le_of_period_square (p : ℕ) (z : ℂ) (hz : z ^ p = 1)
    (s : Finset ℕ) (a : ℂ) (ha : a ^ 2 = p)
    (hperiod : (2 * (∑ k ∈ s, z ^ k) + 1) ^ 2 = p) :
    IntermediateField.adjoin ℚ {a} ≤ cyclotomicField p := by
  let K : IntermediateField ℚ ℂ := cyclotomicField p
  have hzK : z ∈ K := mem_cyclotomicField_of_pow_eq_one hz
  have hsK : (∑ k ∈ s, z ^ k) ∈ K := by
    clear hperiod
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact K.zero_mem
    | @insert k s hk hs =>
      rw [Finset.sum_insert hk]
      exact K.add_mem (pow_mem hzK k) hs
  have hbK : 2 * (∑ k ∈ s, z ^ k) + 1 ∈ K :=
    K.add_mem (K.mul_mem (K.natCast_mem 2) hsK) K.one_mem
  have hsq : a ^ 2 = (2 * (∑ k ∈ s, z ^ k) + 1) ^ 2 := ha.trans hperiod.symm
  have haK : a ∈ K := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]; exact hbK
    · rw [h]; exact K.neg_mem hbK
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact haK

end Feit.DoubleCoverQuadraticPeriodR37
