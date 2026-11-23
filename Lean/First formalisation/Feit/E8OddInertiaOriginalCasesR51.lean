import Feit.E8InvertedOriginalInitialReductionR50
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq

/-! Original odd-inertia case routing. The eight actual affine-node labels
and their orders are reused, not reclassified. The numerical lemmas apply
to the SAME characteristic and field exponent. They do not supply a
rational-form identification, a Jordan label, or a matched-pair outcome.
The original geometric application of these numerical cases is recorded
separately, using the exact retained root datum and Frobenius action. -/
set_option Elab.async false
namespace Feit.E8OddInertiaOriginalCasesR51
open E8SplitPrimeCuspidalTypesR48 E8InvertedOriginalInitialReductionR50

/-- The two involution nodes and the six remaining nodes are exhausted
without an order or centralizer conclusion as an additional hypothesis. -/
theorem original_node_cases (n : NonidentityNode) :
    (nodeOrder n = 2 ∧
      (nonidentityComponents n = [.d8] ∨ nonidentityComponents n = [.e7,.a1])) ∨
    (nodeOrder n = 3 ∧ nonidentityComponents n = [.e6,.a2]) ∨
    ((nodeOrder n = 3 ∨ nodeOrder n = 4 ∨ nodeOrder n = 5 ∨ nodeOrder n = 6) ∧
      (AllA (nonidentityComponents n) ∨ nonidentityComponents n = [.d5,.a3])) := by
  cases n <;> simp [nodeOrder, nonidentityComponents, AllA]

theorem original_prime_residues (p : ℕ) (hp : ¬ 3 ∣ p) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hzero : p % 3 ≠ 0 := fun h => hp (Nat.dvd_of_mod_eq_zero h)
  have hlt := Nat.mod_lt p (by decide : 0 < 3)
  omega

theorem original_one_power (p f : ℕ) (hp : p % 3 = 1) :
    p ^ f % 3 = 1 := by
  simp [Nat.pow_mod, hp]

theorem original_minus_one_even_power (p f : ℕ)
    (hp : p % 3 = 2) (hf : Even f) : p ^ f % 3 = 1 := by
  have hs : p ^ 2 % 3 = 1 := by norm_num [Nat.pow_mod, hp]
  obtain ⟨k, hk⟩ := hf
  rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hs]
  simp

theorem original_minus_one_odd_power (p f : ℕ)
    (hp : p % 3 = 2) (hf : Odd f) : p ^ f % 3 = 2 := by
  have hs : p ^ 2 % 3 = 1 := by norm_num [Nat.pow_mod, hp]
  obtain ⟨k, hk⟩ := hf
  rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod,
    Nat.pow_mod, hs, hp]
  simp

/-- Split E6*A2: when the characteristic has negative residue, the
original field exponent must be even. The positive residue is retained
as a separate split-prime case. -/
theorem original_split_e6a2_cases (p f : ℕ) (hp : ¬ 3 ∣ p)
    (hq : p ^ f % 3 = 1) :
    p % 3 = 1 ∨ (p % 3 = 2 ∧ Even f) := by
  rcases original_prime_residues p hp with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    have hq2 := original_minus_one_odd_power p f h ho
    omega

/-- Nonsplit E6*A2: both the negative characteristic residue and the odd
field exponent are deductions from the same rational-form residue. -/
theorem original_nonsplit_e6a2_cases (p f : ℕ) (hp : ¬ 3 ∣ p)
    (hq : p ^ f % 3 = 2) : p % 3 = 2 ∧ Odd f := by
  rcases original_prime_residues p hp with h | h
  · have hq1 := original_one_power p f h
    omega
  · refine ⟨h, ?_⟩
    apply Nat.not_even_iff_odd.mp
    intro he
    have hq1 := original_minus_one_even_power p f h he
    omega

end Feit.E8OddInertiaOriginalCasesR51
