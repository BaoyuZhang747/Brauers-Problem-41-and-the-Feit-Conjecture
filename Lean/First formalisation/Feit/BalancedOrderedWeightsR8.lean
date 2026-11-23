import Feit.GeneralLinearWeightedTriangularR6

/-! Balancing the original ordered weights preserves the literal ordered
parabolic, equal-weight Laurent centralizer and strict entry conditions over
every commutative ring. No choice of new ordering is made. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.BalancedOrderedWeightsR8
variable (I : Type*) [Fintype I] (w : I → ℤ)

def balanced (i : I) : ℤ := (Fintype.card I:ℤ)*w i-∑j,w j

theorem balanced_sum : ∑i,balanced I w i=0 := by
  unfold balanced
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  simp

theorem balanced_eq_iff (i j : I) : balanced I w i=balanced I w j ↔ w i=w j := by
  letI : Nonempty I := ⟨i⟩
  have hc : (Fintype.card I:ℤ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [balanced,sub_left_inj,mul_right_inj' hc]

theorem balanced_lt_iff (i j : I) : balanced I w i < balanced I w j ↔ w i < w j := by
  letI : Nonempty I := ⟨i⟩
  have hc : (0:ℤ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  simp only [balanced,sub_lt_sub_iff_right,mul_lt_mul_iff_right₀ hc]

theorem balanced_le_iff (i j : I) : balanced I w i ≤ balanced I w j ↔ w i ≤ w j := by
  rw [←not_lt,balanced_lt_iff,not_lt]

variable [DecidableEq I] (A : Type*) [CommRing A]

theorem diagonalPart_eq (m : Matrix I I A) :
    GeneralLinearWeightedTriangularR6.diagonalPart I (balanced I w) A m=
      GeneralLinearWeightedTriangularR6.diagonalPart I w A m := by
  funext i j
  simp only [GeneralLinearWeightedTriangularR6.diagonalPart,balanced_eq_iff]

theorem triangularGroup_eq :
    GeneralLinearWeightedTriangularR6.triangularGroup I (balanced I w) A=
      GeneralLinearWeightedTriangularR6.triangularGroup I w A := by
  ext g
  simp only [GeneralLinearWeightedTriangularR6.mem_triangularGroup,balanced_lt_iff]

theorem centralizer_eq :
    GeneralLinearWeightCentralizerR6.centralizer I (balanced I w) A=
      GeneralLinearWeightCentralizerR6.centralizer I w A := by
  ext g
  simp only [GeneralLinearWeightCentralizerR6.mem_centralizer,ne_eq,balanced_eq_iff]

theorem strict_condition_iff (m : Matrix I I A) :
    (∀i j,balanced I w i ≤ balanced I w j → m i j=(1:Matrix I I A) i j) ↔
      ∀i j,w i ≤ w j → m i j=(1:Matrix I I A) i j := by
  simp only [balanced_le_iff]
end Feit.BalancedOrderedWeightsR8
