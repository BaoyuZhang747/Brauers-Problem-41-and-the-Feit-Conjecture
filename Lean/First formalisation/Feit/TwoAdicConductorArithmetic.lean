import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Two-adic arithmetic used in the family conductor bounds

These are the literal valuation and modular-order calculations used in
`upper_field_detector`, `abelian_two_detector`, and `cyclic_norm_matching`.
They do not assume a character-field bound or identify conductor with degree.
The passage from local unit characters to a field conductor is separate.
-/

namespace Feit.TwoAdicConductorArithmetic

/-- A number congruent to two modulo four has valuation exactly one. -/
theorem valuation_add_two {B : ℕ} (hB : 4 ∣ B) :
    padicValNat 2 (B + 2) = 1 := by
  obtain ⟨k, rfl⟩ := hB
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega,
    padicValNat.mul (by decide) (by omega), padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- The exact lifting calculation for the cyclic cyclotomic carrier.
The manuscript assumes eight divides B; four already suffices here. -/
theorem valuation_one_add_pow {B : ℕ} (hB : 0 < B) (hfour : 4 ∣ B) (j : ℕ) :
    padicValNat 2 ((1 + B) ^ (2 ^ j) - 1) = padicValNat 2 B + j := by
  cases j with
  | zero => simp
  | succ j =>
    have hodd : ¬2 ∣ 1 + B := by
      obtain ⟨k, rfl⟩ := hfour
      omega
    have h := padicValNat.pow_two_sub_one (x := 1 + B) (n := 2 ^ (j + 1)) (by omega) hodd
      (pow_ne_zero (j + 1) (by decide)) (even_two.pow_of_ne_zero (by omega))
    rw [show 1 + B + 1 = B + 2 by omega, valuation_add_two hfour] at h
    simp only [Nat.add_sub_cancel_left, padicValNat.prime_pow] at h
    omega

/-- The exact valuation quoted in both upper-character field detectors. -/
theorem valuation_five_pow (j : ℕ) :
    padicValNat 2 (5 ^ (2 ^ j) - 1) = j + 2 := by
  have h := valuation_one_add_pow (B := 4) (by decide) (by decide) j
  have hv : padicValNat 2 4 = 2 := by
    exact padicValNat.prime_pow (p := 2) 2
  simpa only [Nat.reduceAdd, hv, Nat.add_comm] using h

/-- The valuation gives an exact divisibility criterion, including j = 0. -/
theorem two_pow_dvd_one_add_pow_iff {B : ℕ} (hB : 0 < B) (hfour : 4 ∣ B)
    (j k : ℕ) :
    2 ^ k ∣ (1 + B) ^ (2 ^ j) - 1 ↔ k ≤ padicValNat 2 B + j := by
  have hn : (1 + B) ^ (2 ^ j) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by omega) (pow_ne_zero j (by decide)))
  rw [padicValNat_dvd_iff_le hn, valuation_one_add_pow hB hfour]

theorem two_pow_dvd_five_pow_iff (j k : ℕ) :
    2 ^ k ∣ 5 ^ (2 ^ j) - 1 ↔ k ≤ j + 2 := by
  have hn : 5 ^ (2 ^ j) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) (pow_ne_zero j (by decide)))
  rw [padicValNat_dvd_iff_le hn, valuation_five_pow]

/-- Equivalently, this is precisely when the power fixes a two-power root. -/
theorem five_pow_modEq_one_iff (j k : ℕ) :
    Nat.ModEq (2 ^ k) (5 ^ (2 ^ j)) 1 ↔ k ≤ j + 2 := by
  have hp : 1 ≤ 5 ^ (2 ^ j) :=
    (one_lt_pow₀ (by decide) (pow_ne_zero j (by decide))).le
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hp, two_pow_dvd_five_pow_iff]

/-- The literal order of the principal-unit generator modulo a two-power. -/
theorem orderOf_five (a : ℕ) :
    orderOf (5 : ZMod (2 ^ (a + 2))) = 2 ^ a :=
  ZMod.orderOf_five a

/-- In the detector bounds the two-primary modulus is 4 times the order bound. -/
theorem four_mul_two_pow (a : ℕ) : 4 * 2 ^ a = 2 ^ (a + 2) := by
  simp [pow_add, mul_comm]

theorem eight_mul_two_pow (a : ℕ) : 8 * 2 ^ a = 2 ^ (a + 3) := by
  simp [pow_add, mul_comm]

end Feit.TwoAdicConductorArithmetic
