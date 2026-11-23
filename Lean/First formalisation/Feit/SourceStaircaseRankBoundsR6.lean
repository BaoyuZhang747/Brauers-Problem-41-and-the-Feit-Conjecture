import Feit.FiniteSourceTwoColourTorusR6

/-! Numerical applicability bounds on the actual source ranks. Uniform
staircases of height at least two have rank at least six when k>=2;
the only possible rank-three uniform family has k=3,a=1. Unequal source
staircases have rank at least four, including k=1. Thus the unequal family
never meets the rank-three unitary exception. No group-theoretic property
or manuscript conclusion is supplied as a premise. -/

namespace Feit.SourceStaircaseRankBoundsR6
open StaircaseYoungDiagramsR2 StaircaseDimensionR3 StaircaseInductionRestrictionR3

theorem staircase_card_ge_three {a : ℕ} (ha : 2≤a) : 3≤(staircase a).card := by
  rw [staircase_card]
  exact dimension_ge_three ha

theorem uniform_rank_ge_three_mul (k : ℕ) {a : ℕ} (ha : 2≤a) :
    3*k ≤ OrdinaryUniformTorusLabelR6.rank k a := by
  change 3*k≤k*(staircase a).card
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_left k (staircase_card_ge_three ha)

theorem uniform_rank_ge_six {k a : ℕ} (hk : 2≤k) (ha : 2≤a) :
    6≤OrdinaryUniformTorusLabelR6.rank k a := by
  have h := uniform_rank_ge_three_mul k ha
  omega

theorem uniform_rank_one (k : ℕ) : OrdinaryUniformTorusLabelR6.rank k 1=k := by
  rw [OrdinaryUniformTorusLabelR6.rank_eq]
  simp

theorem uniform_rank_ge_three_iff {k a : ℕ} (hk : 2≤k) (ha : 0<a) :
    3≤OrdinaryUniformTorusLabelR6.rank k a ↔ (a=1 → 3≤k) := by
  by_cases h1 : a=1
  · rw [h1,uniform_rank_one]
    simp
  · have h6 := uniform_rank_ge_six hk (show 2≤a by omega)
    constructor
    · intro _ h
      exact False.elim (h1 h)
    · intro _
      omega

theorem uniform_rank_three_iff {k a : ℕ} (hk : 2≤k) (ha : 0<a) :
    OrdinaryUniformTorusLabelR6.rank k a=3 ↔ k=3 ∧ a=1 := by
  by_cases h1 : a=1
  · rw [h1,uniform_rank_one]
    simp
  · have h6 := uniform_rank_ge_six hk (show 2≤a by omega)
    constructor
    · intro he
      omega
    · rintro ⟨_,he⟩
      exact False.elim (h1 he)

theorem unequal_rank_ge_four_mul (k : ℕ) {a b : ℕ} (hb : 0<b) (hab : b<a) :
    4*k≤FiniteSourceTwoColourTorusR6.rank k a b := by
  have hA := staircase_card_ge_three (show 2≤a by omega)
  have hB := OrdinaryUniformTorusLabelR6.staircase_card_pos hb
  change 4*k≤k*((staircase a).card+(staircase b).card)
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_left k
    (show 4≤(staircase a).card+(staircase b).card by omega)

theorem unequal_rank_ge_four {k a b : ℕ} (hk : 0<k) (hb : 0<b) (hab : b<a) :
    4≤FiniteSourceTwoColourTorusR6.rank k a b := by
  have h := unequal_rank_ge_four_mul k hb hab
  omega

theorem unequal_rank_ne_three {k a b : ℕ} (hk : 0<k) (hb : 0<b) (hab : b<a) :
    FiniteSourceTwoColourTorusR6.rank k a b≠3 := by
  have h := unequal_rank_ge_four hk hb hab
  omega

end Feit.SourceStaircaseRankBoundsR6
