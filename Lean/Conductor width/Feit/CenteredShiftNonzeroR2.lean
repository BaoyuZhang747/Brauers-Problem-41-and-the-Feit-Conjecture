import Feit.CenteredJordanSumR2

/-! A genuine nonzero entry of the original centered Jordan covector.
The source string lengths k,2k,...,ak include a length at least two when
k>=2 and a>=1. No nontrivial character premise is introduced. -/

namespace Feit.CenteredJordanSumR2

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ)

omit [Fintype S] in
theorem shiftOperator_ne_zero (h : ∃ s, 2 ≤ lengths s) : shiftOperator lengths K ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  intro hz
  have he := congrArg (fun X : Matrix (Index lengths) (Index lengths) K =>
    X ⟨s, ⟨1, by omega⟩⟩ ⟨s, ⟨0, by omega⟩⟩) hz
  simp [shiftOperator, Matrix.blockDiagonal'_apply,
    JordanStringMatricesR2.shift, JordanStringMatricesR2.translation] at he

/-- The literal finite family k,2k,...,ak contains a nonzero shift block. -/
theorem staircase_shiftOperator_ne_zero (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    shiftOperator (fun i : Fin a => k * (i.val + 1)) K ≠ 0 := by
  apply shiftOperator_ne_zero
  refine ⟨⟨0, ha⟩, ?_⟩
  simpa using hk

end Feit.CenteredJordanSumR2
