import Feit.E8CubicOriginalCyclotomicPrimeDivisorR51

/-! The original order-thirty zero-phase deduction. The same-alpha coset
conductor lower bound is a separate original producer, not the b-relative
least modulus. This file derives the contradictory three-part natively. -/
namespace Feit.E8CubicOriginalZeroPhaseR51

open E8CubicOriginalCyclotomicSubstitutionR51

theorem three_not_dvd_thirty_norm (Q : ℕ) : ¬3 ∣ cyclotomicNorm 30 Q := by
  intro hd
  obtain ⟨o, k, ho, hrel⟩ :=
    E8CubicOriginalCyclotomicPrimeDivisorR51.prime_divisor_order_relation
      30 Q 3 (by decide) Nat.prime_three hd
  have hm := E8CubicOriginalThirtyPrimeR51.prime_one_mod_thirty_of_order_relation
    3 o k Nat.prime_three ho hrel
  norm_num [Nat.ModEq] at hm

/-- Removing a divisor of the prime-to-three factor leaves exactly the
original three-part of every nonzero-support coset element's order. -/
theorem original_phase_zero (j : Fin 3) (a t r u₀ n size Q : ℕ)
    (hr : r = 3 ^ a * t) (hu₀t : u₀ ∣ t) (ht : ¬3 ∣ t)
    (hn : n ∣ cyclotomicNorm 30 Q) (hsize : size = (r / u₀) * n)
    (hconductor : j ≠ 0 → 3 ^ (a + 1) ∣ size) : j = 0 := by
  by_contra hj
  have hdiv := hconductor hj
  have htn : ¬3 ∣ (t / u₀) * n := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with hleft | hright
    · exact ht (hleft.trans (Nat.div_dvd_of_dvd hu₀t))
    · exact three_not_dvd_thirty_norm Q (hright.trans hn)
  apply htn
  have hdegree : r / u₀ = 3 ^ a * (t / u₀) := by
    rw [hr, Nat.mul_div_assoc _ hu₀t]
  rw [hsize, hdegree, pow_succ, Nat.mul_assoc] at hdiv
  exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))).mp hdiv

end Feit.E8CubicOriginalZeroPhaseR51
