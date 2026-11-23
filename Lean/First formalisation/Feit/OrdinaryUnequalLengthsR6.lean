import Feit.FiniteSourceTwoColourTorusR6

/-! Literal full row lengths for the unequal staircase family. These are the
row sums k*(delta_a+delta_b), not concatenated strings and not the residual
allocation target. The exact rank, positive distinct lengths, shortest string
and a long string are derived, including k=1. Source:
unequal_staircases.tex 94--109. No wavefront or multiplicity assertion is input. -/

noncomputable section
open scoped BigOperators
namespace Feit.OrdinaryUnequalLengthsR6
open StaircaseYoungDiagramsR2 FiniteSourceTwoColourTorusR6

def lengths (k a b : ℕ) (i : Fin a) : ℕ := k * ((a - i.val) + (b - i.val))

theorem lengths_row_sum (k a b : ℕ) (i : Fin a) :
    lengths k a b i = k * ((staircase a).rowLen i.val + (staircase b).rowLen i.val) := by
  simp only [lengths, staircase_rowLen]

theorem lengths_one_based (k a b : ℕ) (i : Fin a) :
    lengths k a b i = if i.val + 1 ≤ b then
      k * (a + b + 2 - 2 * (i.val + 1)) else k * (a + 1 - (i.val + 1)) := by
  dsimp [lengths]
  split_ifs with hi
  · congr 1
    omega
  · congr 1
    omega

theorem sum_lengths_rank (k a b : ℕ) (hba : b ≤ a) :
    (∑ i, lengths k a b i) = rank k a b := by
  have ha := columns_card_of_le_staircase (σ := staircase a) le_rfl (le_refl a)
  have hb := columns_card_of_le_staircase (σ := staircase b) le_rfl hba
  simp only [staircase_transpose, staircase_rowLen] at ha hb
  change (∑ i : Fin a, k * ((a - i.val) + (b - i.val))) =
    k * ((staircase a).card + (staircase b).card)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, ← ha, ← hb]

theorem lengths_pos (k a b : ℕ) (hk : 0 < k) (i : Fin a) :
    0 < lengths k a b i := by
  exact Nat.mul_pos hk (by have := i.isLt; omega)

theorem lengths_strictAnti (k a b : ℕ) (hk : 0 < k) :
    StrictAnti (lengths k a b) := by
  intro i j hij
  apply Nat.mul_lt_mul_of_pos_left _ hk
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val < j.val := hij
  omega

theorem lengths_injective (k a b : ℕ) (hk : 0 < k) :
    Function.Injective (lengths k a b) := (lengths_strictAnti k a b hk).injective

theorem lengths_last (k a b : ℕ) (hab : b < a) :
    lengths k a b ⟨a - 1, by omega⟩ = k := by
  dsimp [lengths]
  have h1 : a - (a - 1) = 1 := by omega
  have h2 : b - (a - 1) = 0 := by omega
  rw [h1, h2, Nat.add_zero, Nat.mul_one]

theorem nontrivial (k a b : ℕ) (hk : 0 < k) (hb : 0 < b) (hab : b < a) :
    ∃ i, 2 ≤ lengths k a b i := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  simp only [lengths, Nat.sub_zero]
  calc
    2 ≤ a + b := by omega
    _ = 1 * (a + b) := (one_mul _).symm
    _ ≤ k * (a + b) := Nat.mul_le_mul_right _ hk

end Feit.OrdinaryUnequalLengthsR6
