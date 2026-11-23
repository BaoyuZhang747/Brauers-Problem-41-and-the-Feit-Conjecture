import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Square-fixing field automorphisms are trivial, without a finiteness or
characteristic assumption. No original root-parameter dictionary is supplied
or constructed here. -/
namespace Feit.FieldSquareFixingR22

variable {k : Type*} [Field k]

theorem eq_refl_of_sq (sigma : k ≃+* k)
    (h : ∀ x : k, sigma (x ^ 2) = x ^ 2) : sigma = RingEquiv.refl k := by
  apply RingEquiv.ext
  intro x
  change sigma x = x
  have hs (a : k) : sigma a ^ 2 = a ^ 2 := by
    simpa only [map_pow] using h a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs x) with hx | hx
  · exact hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs (x + 1)) with hp | hp
  · have hp' : sigma x + 1 = x + 1 := by
      simpa only [map_add, map_one] using hp
    exact add_right_cancel hp'
  · have hp' : -x + 1 = -x + (-1) := by
      simpa only [map_add, map_one, hx, neg_add] using hp
    have h1 : (1 : k) = -1 := add_left_cancel hp'
    calc
      sigma x = -x := hx
      _ = (-1 : k) * x := (neg_one_mul x).symm
      _ = (1 : k) * x := by rw [← h1]
      _ = x := one_mul x

theorem eq_refl_of_nonzero_sq (sigma : k ≃+* k)
    (h : ∀ x : k, x ≠ 0 → sigma (x ^ 2) = x ^ 2) :
    sigma = RingEquiv.refl k := by
  apply eq_refl_of_sq sigma
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  · exact h x hx

theorem eq_refl_of_units_sq (sigma : k ≃+* k)
    (h : ∀ u : kˣ, sigma ((u : k) ^ 2) = (u : k) ^ 2) :
    sigma = RingEquiv.refl k := by
  apply eq_refl_of_nonzero_sq sigma
  intro x hx
  simpa only [Units.val_mk0] using h (Units.mk0 x hx)

end Feit.FieldSquareFixingR22
