import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Commute

/-! Original D4 A1^3 Case 1: the SAME odd-order parameter determines the
parity of the actual field correction. The final monoid statement applies
to scheme endomorphisms; it never inverts a Frobenius morphism. -/
set_option Elab.async false
namespace Feit.EvenDTrialityA1CubedParityR51

private theorem power_iterate {G : Type*} [Group G]
    (a : G) (q : ℕ) (s : ℤ) (h : a ^ q = a ^ s) (r : ℕ) :
    a ^ (q ^ r) = a ^ (s ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      a ^ (q ^ (r + 1)) = (a ^ q) ^ (q ^ r) := by rw [pow_succ', pow_mul]
      _ = (a ^ s) ^ (q ^ r) := congrArg (fun x => x ^ (q ^ r)) h
      _ = (a ^ (q ^ r)) ^ s := by
        rw [← zpow_natCast, ← zpow_mul, Int.mul_comm, zpow_mul, zpow_natCast]
      _ = (a ^ (s ^ r)) ^ s := congrArg (fun x => x ^ s) ih
      _ = a ^ (s ^ (r + 1)) := by rw [← zpow_mul, pow_succ]

private theorem parameter_ne_inverse {G : Type*} [Group G]
    (a : G) (hodd : Odd (orderOf a)) (hne : 1 < orderOf a) : a ≠ a⁻¹ := by
  intro h
  have hs : a ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun x => a * x) h).trans (mul_inv_cancel a)
  have hd : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one hs
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · omega
  · have hm := Nat.odd_iff.mp hodd
    omega

/-- The signs are the literal integer exponents (-1)^e and (-1)^kappa.
Neither e nor kappa needs an extra 0-or-1 hypothesis: the result records
exactly their parity, as needed by the original involution. -/
theorem original_parameter_parity {G : Type*} [Group G]
    (a : G) (hodd : Odd (orderOf a)) (hne : 1 < orderOf a)
    (d f r e kappa : ℕ) (hfr : f = d * r)
    (hsmall : a ^ (2 ^ d) = a ^ ((-1 : ℤ) ^ e))
    (hlarge : a ^ (2 ^ f) = a ^ ((-1 : ℤ) ^ kappa)) :
    (e * r) % 2 = kappa % 2 := by
  have hi := power_iterate a (2 ^ d) ((-1 : ℤ) ^ e) hsmall r
  have hq : a ^ ((2 ^ d) ^ r) = a ^ ((-1 : ℤ) ^ kappa) := by
    simpa only [hfr, pow_mul] using hlarge
  have hs : a ^ ((-1 : ℤ) ^ (e * r)) = a ^ ((-1 : ℤ) ^ kappa) := by
    simpa only [pow_mul] using hi.symm.trans hq
  have ha := parameter_ne_inverse a hodd hne
  rw [neg_one_pow_eq_pow_mod_two (e * r), neg_one_pow_eq_pow_mod_two kappa] at hs
  rcases Nat.mod_two_eq_zero_or_one (e * r) with he | he <;>
    rcases Nat.mod_two_eq_zero_or_one kappa with hk | hk
  · simp only [he, hk]
  · exact False.elim (ha (by simpa only [he, hk, pow_zero, pow_one,
      zpow_one, zpow_neg_one] using hs))
  · exact False.elim (ha (by simpa only [he, hk, pow_zero, pow_one,
      zpow_one, zpow_neg_one] using hs.symm))
  · simp only [he, hk]

/-- Specialize n to the actual Int(n_b), phi to F_(2^d), and Fq to F_(2^f).
The rank-one/pinning source supplies n^2=1 and commutation. The SAME
parameter parity then derives sigma^r=F instead of assuming that outcome. -/
theorem original_corrected_field_power {G : Type*} [Group G]
    (a : G) (hodd : Odd (orderOf a)) (hne : 1 < orderOf a)
    (d f r e kappa : ℕ) (hfr : f = d * r)
    (hsmall : a ^ (2 ^ d) = a ^ ((-1 : ℤ) ^ e))
    (hlarge : a ^ (2 ^ f) = a ^ ((-1 : ℤ) ^ kappa))
    {M : Type*} [Monoid M] (n phi Fq : M)
    (hn : n ^ 2 = 1) (hcomm : Commute n phi) (hFq : phi ^ r = Fq) :
    (n ^ e * phi) ^ r = n ^ kappa * Fq := by
  have hp := original_parameter_parity a hodd hne d f r e kappa hfr hsmall hlarge
  calc
    (n ^ e * phi) ^ r = (n ^ e) ^ r * phi ^ r := (hcomm.pow_left e).mul_pow r
    _ = n ^ (e * r) * Fq := by rw [← pow_mul, hFq]
    _ = n ^ kappa * Fq := by
      rw [pow_eq_pow_mod (e * r) hn, hp, ← pow_eq_pow_mod kappa hn]

end Feit.EvenDTrialityA1CubedParityR51
