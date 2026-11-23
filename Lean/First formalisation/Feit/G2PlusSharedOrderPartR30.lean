import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The arithmetic order-part comparison in the even-exponent G2[1]
argument. The same prime and orders are obtained by G2PlusPhiSixPrimeR29.
Native LTE implements the manuscript's geometric-sum valuation step;
no group, Sylow subgroup or block-theoretic assertion is assumed here. -/
namespace Feit.G2PlusSharedOrderPartR30

set_option Elab.async false

private theorem not_dvd_pow_sub_one (t ell k d : ℕ) (ht : 1 < t)
    (horder : orderOf (t : ZMod ell) = d) (hk : ¬ d ∣ k) :
    ¬ ell ∣ t ^ k - 1 := by
  intro hd
  have hle : 1 ≤ t ^ k := one_le_pow_of_one_le' ht.le k
  have hz := (ZMod.natCast_eq_zero_iff (t ^ k - 1) ell).mpr hd
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at hz
  have hp : (t : ZMod ell) ^ k = 1 := sub_eq_zero.mp hz
  have ho := orderOf_dvd_of_pow_eq_one hp
  rw [horder] at ho
  exact hk ho

/-- The original full Ree and split G2 order polynomials have the same
valuation at the SAME selected prime. -/
theorem order_part_eq (t a ell : ℕ) (ht : 1 < t)
    (hell : ell.Prime) (hbound : 7 ≤ ell) (hnot : ¬ ell ∣ t)
    (horder6 : orderOf (t : ZMod ell) = 6)
    (horder3 : orderOf (((t ^ (2 ^ a)) : ℕ) : ZMod ell) = 3) :
    (t ^ 3 * (t - 1) * (t ^ 3 + 1)).factorization ell =
      ((t ^ (2 ^ a)) ^ 6 * ((t ^ (2 ^ a)) ^ 2 - 1) *
        ((t ^ (2 ^ a)) ^ 6 - 1)).factorization ell := by
  letI : Fact ell.Prime := ⟨hell⟩
  let q : ℕ := t ^ (2 ^ a)
  have htwo : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hq : 1 < q := one_lt_pow' ht htwo
  have ht3 : 1 < t ^ 3 := one_lt_pow' ht (by decide)
  have ht6 : 1 < t ^ 6 := one_lt_pow' ht (by decide)
  have hq2 : 1 < q ^ 2 := one_lt_pow' hq (by decide)
  have hq6 : 1 < q ^ 6 := one_lt_pow' hq (by decide)
  have ht0 : t ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hodd : Odd ell := hell.odd_of_ne_two (by omega)
  have hn2 : ¬ ell ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hnpow : ¬ ell ∣ 2 ^ a := fun hd => hn2 (hell.dvd_of_dvd_pow hd)
  have ht3not : ¬ ell ∣ t ^ 3 := fun hd => hnot (hell.dvd_of_dvd_pow hd)
  have ht6not : ¬ ell ∣ t ^ 6 := fun hd => hnot (hell.dvd_of_dvd_pow hd)
  have hqnot : ¬ ell ∣ q := fun hd => hnot (hell.dvd_of_dvd_pow hd)
  have hq6not : ¬ ell ∣ q ^ 6 := fun hd => hqnot (hell.dvd_of_dvd_pow hd)
  have htmnot : ¬ ell ∣ t - 1 := by
    simpa only [pow_one] using
      not_dvd_pow_sub_one t ell 1 6 ht horder6 (by decide)
  have ht3mnot : ¬ ell ∣ t ^ 3 - 1 :=
    not_dvd_pow_sub_one t ell 3 6 ht horder6 (by decide)
  have hq2mnot : ¬ ell ∣ q ^ 2 - 1 :=
    not_dvd_pow_sub_one q ell 2 3 hq horder3 (by decide)
  have ht6div : ell ∣ t ^ 6 - 1 := by
    have hp : (t : ZMod ell) ^ 6 = 1 := by
      simpa only [horder6] using pow_orderOf_eq_one (t : ZMod ell)
    apply (ZMod.natCast_eq_zero_iff _ ell).mp
    rw [Nat.cast_sub ht6.le, Nat.cast_pow, Nat.cast_one, hp, sub_self]
  have hLTE := padicValNat.pow_sub_pow hodd ht6 ht6div ht6not htwo
  have hpower : (t ^ 6) ^ (2 ^ a) = q ^ 6 := by
    dsimp [q]
    simp only [← pow_mul]
    rw [Nat.mul_comm 6 (2 ^ a)]
  have hval : padicValNat ell (q ^ 6 - 1) = padicValNat ell (t ^ 6 - 1) := by
    simpa only [hpower, one_pow, padicValNat.eq_zero_of_not_dvd hnpow, add_zero] using hLTE
  have hfactor : t ^ 6 - 1 = (t ^ 3 - 1) * (t ^ 3 + 1) := by
    nlinarith [Nat.sub_add_cancel ht3.le, Nat.sub_add_cancel ht6.le]
  have hRee : padicValNat ell (t ^ 3 * (t - 1) * (t ^ 3 + 1)) =
      padicValNat ell (t ^ 3 + 1) := by
    rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ ht0) (Nat.sub_ne_zero_of_lt ht))
      (by positivity), padicValNat.mul (pow_ne_zero _ ht0) (Nat.sub_ne_zero_of_lt ht),
      padicValNat.eq_zero_of_not_dvd ht3not, padicValNat.eq_zero_of_not_dvd htmnot]
    simp
  have hsplit : padicValNat ell (q ^ 6 * (q ^ 2 - 1) * (q ^ 6 - 1)) =
      padicValNat ell (q ^ 6 - 1) := by
    rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ hq0) (Nat.sub_ne_zero_of_lt hq2))
      (Nat.sub_ne_zero_of_lt hq6),
      padicValNat.mul (pow_ne_zero _ hq0) (Nat.sub_ne_zero_of_lt hq2),
      padicValNat.eq_zero_of_not_dvd hq6not, padicValNat.eq_zero_of_not_dvd hq2mnot]
    simp
  have hReeSix : padicValNat ell (t ^ 6 - 1) = padicValNat ell (t ^ 3 + 1) := by
    rw [hfactor, padicValNat.mul (Nat.sub_ne_zero_of_lt ht3) (by positivity),
      padicValNat.eq_zero_of_not_dvd ht3mnot, zero_add]
  rw [Nat.factorization_def _ hell, Nat.factorization_def _ hell]
  change padicValNat ell (t ^ 3 * (t - 1) * (t ^ 3 + 1)) =
    padicValNat ell (q ^ 6 * (q ^ 2 - 1) * (q ^ 6 - 1))
  rw [hRee, hsplit, hval, hReeSix]

#check order_part_eq

end Feit.G2PlusSharedOrderPartR30
