import Mathlib.RingTheory.SimpleRing.Basic

/-! Two nonzero elements of one simple ring have a nonzero cross-corner.
The proof uses the actual two-sided annihilator ideal, without a matrix
description, finite dimension, or a splitting-field assumption. -/

namespace Feit.SimpleRingCrossCornerR18

variable {A : Type*} [Ring A] [IsSimpleRing A]

theorem exists_cross_corner (e f : A) (he : e ≠ 0) (hf : f ≠ 0) :
    ∃ u : A, f * u * e ≠ 0 := by
  classical
  by_contra h
  have hzero : ∀ u : A, f * u * e = 0 := by simpa only [not_exists, not_not] using h
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk'
    {x | ∀ a : A, f * a * x = 0}
    (by intro a; exact mul_zero _)
    (by
      intro x y hx hy a
      rw [mul_add, hx a, hy a, add_zero])
    (by
      intro x hx a
      rw [mul_neg, hx a, neg_zero])
    (by
      intro x y hy a
      simpa only [mul_assoc] using hy (a * x))
    (by
      intro x y hx a
      rw [← mul_assoc, hx a, zero_mul])
  have heI : e ∈ I := by
    simpa only [I, TwoSidedIdeal.mem_mk', Set.mem_setOf_eq] using hzero
  have hone := IsSimpleRing.one_mem_of_ne_zero_mem I he heI
  have hall : ∀ a : A, f * a * 1 = 0 := by
    simpa only [I, TwoSidedIdeal.mem_mk', Set.mem_setOf_eq] using hone
  exact hf (by simpa only [mul_one] using hall 1)

end Feit.SimpleRingCrossCornerR18
