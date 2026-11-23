import Feit.FieldSquareFixingR22
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring.Basic

/-! Every additive subgroup containing the squares of a finite field is the whole field. -/
namespace Feit.FiniteFieldAdditiveSquaresR24

/-- Squares additively generate a finite field, including characteristic two. -/
theorem mem_of_sq_mem {k : Type*} [Field k] [Finite k]
    (H : AddSubgroup k) (hs : ∀ s : k, s ^ 2 ∈ H) (x : k) : x ∈ H := by
  classical
  by_cases htwo : (2 : k) = 0
  · letI : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo
    obtain ⟨s, hsx⟩ :=
      (Finite.surjective_of_injective (CharTwo.sq_injective (R := k))) x
    rw [← hsx]
    exact hs s
  · have hsum : (x + 1) / 2 + (x - 1) / 2 = x := by
      rw [← add_div, div_eq_iff htwo]
      ring1
    have hdiff : (x + 1) / 2 - (x - 1) / 2 = 1 := by
      rw [← sub_div, div_eq_iff htwo]
      ring1
    have hx : ((x + 1) / 2) ^ 2 - ((x - 1) / 2) ^ 2 = x := by
      rw [sq_sub_sq, hsum, hdiff, mul_one]
    rw [← hx]
    exact H.sub_mem (hs ((x + 1) / 2)) (hs ((x - 1) / 2))

end Feit.FiniteFieldAdditiveSquaresR24
