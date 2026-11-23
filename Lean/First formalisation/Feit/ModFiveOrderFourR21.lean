import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-! The manuscript's multiplicative-order-four condition modulo five gives
exactly the two residues used by the constructed torus-point cancellation.
The finite arithmetic is kernel checked; no residue hypothesis is added. -/
namespace Feit.ModFiveOrderFourR21

theorem residues_of_order_four (a : ZMod 5) (ha : orderOf a = 4) :
    a = 2 ∨ a = 3 := by
  have hfour : a ^ 4 = 1 := by
    simpa only [ha] using pow_orderOf_eq_one a
  have htwo : a ^ 2 ≠ 1 := by
    intro h
    have hd : (4 : ℕ) ∣ 2 := by
      simpa only [ha] using orderOf_dvd_of_pow_eq_one h
    exact (by decide : ¬ (4 : ℕ) ∣ 2) hd
  have hfinite : ∀ x : ZMod 5, x ^ 4 = 1 → x ^ 2 ≠ 1 → x = 2 ∨ x = 3 := by
    decide
  exact hfinite a hfour htwo

theorem mod_eq_two_or_three (p : ℕ) (hp : orderOf (p : ZMod 5) = 4) :
    p % 5 = 2 ∨ p % 5 = 3 := by
  rcases residues_of_order_four (p : ZMod 5) hp with h | h
  · left
    simpa only [ZMod.val_natCast, ZMod.val_ofNat] using congrArg ZMod.val h
  · right
    simpa only [ZMod.val_natCast, ZMod.val_ofNat] using congrArg ZMod.val h

end Feit.ModFiveOrderFourR21
