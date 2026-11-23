import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace Feit.G2PlusPhiSixPrimeR29

set_option Elab.async false

/-- The prime used in the even-exponent proof has exact order six on the Ree parameter. -/
theorem exists_prime_order_six (t : ℕ) (ht : 1 < t) (hodd : Odd t) (hthree : 3 ∣ t) :
    ∃ ell : ℕ, ell.Prime ∧ 7 ≤ ell ∧ ell ∣ t ^ 2 - t + 1 ∧
      ¬ ell ∣ t ∧ orderOf (t : ZMod ell) = 6 := by
  have hle : t ≤ t ^ 2 := by nlinarith
  have hlarge : t ^ 2 - t + 1 ≠ 1 := by
    have : 2 * t ≤ t ^ 2 := by nlinarith
    omega
  obtain ⟨ell, hell, hdiv⟩ := Nat.exists_prime_and_dvd hlarge
  have hne2 : ell ≠ 2 := by
    intro he
    subst ell
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    have htmod : t % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsmod : t ^ 2 % 2 = 1 := by simp [Nat.pow_mod, htmod]
    omega
  have hne3 : ell ≠ 3 := by
    intro he
    subst ell
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    have htmod := Nat.mod_eq_zero_of_dvd hthree
    have hsmod : t ^ 2 % 3 = 0 := by simp [Nat.pow_mod, htmod]
    omega
  letI : Fact ell.Prime := ⟨hell⟩
  have htwo : (2 : ZMod ell) ≠ 0 := by
    intro hz
    exact hne2 ((Nat.prime_dvd_prime_iff_eq hell (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 2 ell).mp hz))
  have hthree' : (3 : ZMod ell) ≠ 0 := by
    intro hz
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hell (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 3 ell).mp hz))
  let x : ZMod ell := t
  have hpoly : x ^ 2 - x + 1 = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff (t ^ 2 - t + 1) ell).mpr hdiv
    simpa only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] using hc
  have hx : x ≠ 0 := by
    intro hz
    simpa [hz] using hpoly
  have hcube : x ^ 3 = -1 := by
    linear_combination (x + 1) * hpoly
  have hsix : x ^ 6 = 1 := by
    calc
      x ^ 6 = (x ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hcube]; ring
  have hcube_ne : x ^ 3 ≠ 1 := by
    intro he
    apply htwo
    linear_combination hcube - he
  have hsquare_ne : x ^ 2 ≠ 1 := by
    intro he
    have heq : x = 2 := by linear_combination he - hpoly
    apply hthree'
    calc
      (3 : ZMod ell) = x ^ 2 - x + 1 := by rw [heq]; norm_num
      _ = 0 := hpoly
  have horder : orderOf x = 6 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) hsix
    intro p hp hpd
    have hp23 : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (by simpa using hpd)
    rcases hp23 with hp2 | hp3
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp2
      subst p
      simpa using hcube_ne
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3
      subst p
      simpa using hsquare_ne
  have hbound : 7 ≤ ell := by
    have ho := ZMod.orderOf_dvd_card_sub_one hx
    rw [horder] at ho
    have hl := hell.two_le
    have := Nat.le_of_dvd (by omega : 0 < ell - 1) ho
    omega
  refine ⟨ell, hell, hbound, hdiv, ?_, horder⟩
  intro hd
  exact hx ((ZMod.natCast_eq_zero_iff t ell).mpr hd)

/-- Raising the same order-six element to a positive power of two gives order three. -/
theorem power_order_three (t ell a : ℕ) (ha : 0 < a)
    (horder : orderOf (t : ZMod ell) = 6) :
    orderOf ((t ^ (2 ^ a) : ℕ) : ZMod ell) = 3 := by
  have htwo : orderOf ((t : ZMod ell) ^ 2) = 3 := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [horder]; decide), horder]
  cases a with
  | zero => omega
  | succ k =>
    have hc : (orderOf ((t : ZMod ell) ^ 2)).Coprime (2 ^ k) := by
      rw [htwo]
      exact (by decide : Nat.Coprime 3 2).pow_right k
    have he : ((t ^ (2 ^ (k + 1)) : ℕ) : ZMod ell) =
        ((t : ZMod ell) ^ 2) ^ (2 ^ k) := by
      simp only [Nat.cast_pow]
      rw [← pow_mul]
      congr 1
      simp [pow_succ, mul_comm]
    rw [he, hc.orderOf_pow, htwo]

/-- The same prime is a prime divisor of the original split parameter's third cyclotomic factor. -/
theorem exists_same_prime (t a : ℕ) (ht : 1 < t) (hodd : Odd t)
    (hthree : 3 ∣ t) (ha : 0 < a) :
    ∃ ell : ℕ, ell.Prime ∧ 7 ≤ ell ∧ ell ∣ t ^ 2 - t + 1 ∧
      ¬ ell ∣ t ∧ orderOf (t : ZMod ell) = 6 ∧
      orderOf ((t ^ (2 ^ a) : ℕ) : ZMod ell) = 3 ∧
      ell ∣ (t ^ (2 ^ a)) ^ 2 + t ^ (2 ^ a) + 1 := by
  obtain ⟨ell, hell, hbound, hdiv, hnot, horder⟩ :=
    exists_prime_order_six t ht hodd hthree
  letI : Fact ell.Prime := ⟨hell⟩
  have ho := power_order_three t ell a ha horder
  let q : ZMod ell := (t ^ (2 ^ a) : ℕ)
  have hcube : q ^ 3 = 1 := by
    have hqorder : orderOf q = 3 := ho
    simpa only [hqorder] using pow_orderOf_eq_one q
  have hne : q ≠ 1 := by
    intro he
    have : orderOf q = 1 := by simp [he]
    change orderOf q = 3 at ho
    omega
  have hmul : (q - 1) * (q ^ 2 + q + 1) = 0 := by
    linear_combination hcube
  have hpoly := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨ell, hell, hbound, hdiv, hnot, horder, ho, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ ell).mp
  simpa only [q, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hpoly

#check exists_same_prime

end Feit.G2PlusPhiSixPrimeR29
