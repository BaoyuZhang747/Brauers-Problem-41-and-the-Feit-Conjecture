import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum

/-! The arithmetic deduction in the last paragraph of the original cubic
argument. The integral torus partition is a separate original deduction:
here its divisibility consequence is an explicit hypothesis. -/
set_option Elab.async false
namespace Feit.E8CubicTotientPrimeR51

theorem nine_not_dvd_thirty_mul {N : ℕ} (hN : ¬ 3 ∣ N) : ¬ 9 ∣ 30 * N := by
  rintro ⟨a, ha⟩
  have hthree : 3 ∣ 10 * N := ⟨a, by omega⟩
  exact hN ((Nat.prime_three.dvd_mul.mp hthree).resolve_left (by decide))

theorem three_dvd_totient_of_prime_divisor {p m : ℕ} (hp : p.Prime)
    (hpm : p ∣ m) (hres : p % 3 = 1) : 3 ∣ m.totient := by
  have hpred : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have ht : p - 1 ∣ m.totient := by
    simpa only [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpm
  exact hpred.trans ht

/-- Two distinct prime factors would contribute two factors of three to
the totient. Squarefreeness supplies the coprime factorization. -/
theorem original_prime_and_exact_three_part {m N : ℕ}
    (hm : 1 < m) (hsq : Squarefree m)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1)
    (hdiv : m * m.totient ∣ 30 * N) (hN : ¬ 3 ∣ N) :
    m.Prime ∧ 3 ∣ m - 1 ∧ ¬ 9 ∣ m - 1 := by
  have hnot : ¬ 9 ∣ m.totient := by
    intro h
    exact nine_not_dvd_thirty_mul hN
      ((dvd_mul_of_dvd_right h m).trans hdiv)
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨k, hmk⟩ := hpm
  have hcop : p.Coprime k := Nat.coprime_of_squarefree_mul (hmk ▸ hsq)
  have hk : k = 1 := by
    by_contra hk
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk
    have hpd : p ∣ m := by rw [hmk]; exact dvd_mul_right p k
    have hqd : q ∣ m := by rw [hmk]; exact dvd_mul_of_dvd_right hqk p
    have hp3 : 3 ∣ p.totient :=
      three_dvd_totient_of_prime_divisor hp dvd_rfl (hprimes p hp hpd)
    have hk3 : 3 ∣ k.totient :=
      three_dvd_totient_of_prime_divisor hq hqk (hprimes q hq hqd)
    apply hnot
    rw [hmk, Nat.totient_mul hcop]
    exact mul_dvd_mul hp3 hk3
  have hmp : m = p := by simpa only [hk, Nat.mul_one] using hmk
  have hmprime : m.Prime := by simpa only [hmp] using hp
  refine ⟨hmprime, ?_, ?_⟩
  · have hres := hprimes m hmprime dvd_rfl
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · simpa only [Nat.totient_prime hmprime] using hnot

end Feit.E8CubicTotientPrimeR51
