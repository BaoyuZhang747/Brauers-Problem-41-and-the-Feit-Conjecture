import Feit.E8CubicOriginalLatticeObstructionR51
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

/-! The compact polynomial and rank-eight arithmetic in the original joint-torus
argument. The rational-torus/root-system dictionary stays a precise published
input. No original common torus, order-3m0 element or desired exclusion is assumed. -/
set_option Elab.async false
namespace Feit.E8CubicOriginalTorusPolynomialsR51
open Polynomial E8CubicOriginalLatticeObstructionR51

theorem original_cyclotomic_nine :
    cyclotomic 9 ℤ = X ^ 6 + X ^ 3 + 1 := by
  rw [show 9 = 3 ^ (1 + 1) by rfl,
    cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]
  ring

theorem original_cyclotomic_ten :
    cyclotomic 10 ℤ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero 2 ℤ)
  rw [show 10 = 2 * 5 by rfl,
    ← cyclotomic_expand_eq_cyclotomic_mul (by decide : Nat.Prime 5) (by norm_num)]
  simp
  ring

/-- The negative A4 Coxeter factor and its fixed complement give this
literal torus polynomial after applying the universal Coxeter dictionary. -/
theorem original_negative_a4_polynomial :
    (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X + 1) ^ 4 =
      cyclotomic 10 ℤ * (X + 1) ^ 4 := by
  rw [original_cyclotomic_ten]

/-- Two negative signed cycles have even total sign and the stated
characteristic factorization on the same D8 coordinate space. -/
theorem original_signed_d8_polynomial :
    ((X ^ 7 + 1) * (X + 1) : Polynomial ℤ) =
      cyclotomic 14 ℤ * (X + 1) ^ 2 := by
  rw [original_cyclotomic_fourteen]
  ring

/-- The three indices ruled out by a torus order prime to three. -/
theorem original_three_divides_factors (q : ℤ) (hq : q % 3 = 2) :
    3 ∣ q + 1 ∧ 3 ∣ q ^ 2 - q + 1 ∧ 3 ∣ q ^ 6 - q ^ 3 + 1 := by
  constructor
  · exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
  constructor <;> apply Int.dvd_iff_emod_eq_zero.mpr <;>
    norm_num [Int.add_emod, Int.sub_emod, pow_succ, Int.mul_emod, hq]

/-- In the exceptional seven case, q=-1 already forces seven into Phi14. -/
theorem original_seven_divides_fourteen (q : ℤ) (hq : q % 7 = 6) :
    7 ∣ q ^ 6 - q ^ 5 + q ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
  apply Int.dvd_iff_emod_eq_zero.mpr
  norm_num [Int.add_emod, Int.sub_emod, pow_succ, Int.mul_emod, hq]

/-- For a higher ell-power cyclotomic index, the universal degree formula
leaves only ell=7, d=2, and the first extra power. The actual order list is
retained explicitly; no original torus selection is an assumption. -/
theorem original_higher_index_rank_eight (d ell k : ℕ)
    (hd : d = 2 ∨ d = 6 ∨ d = 9 ∨ d = 10 ∨ d = 14 ∨ d = 18)
    (hell : 7 ≤ ell) (hres : ell % 3 = 1)
    (hdegree : d.totient * ell ^ k * (ell - 1) ≤ 8) :
    d = 2 ∧ ell = 7 ∧ k = 0 := by
  have hpow : 0 < ell ^ k := pow_pos (by omega) _
  have hsub : 6 ≤ ell - 1 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hdegree
    have hle : ell - 1 ≤ ell ^ k * (ell - 1) := by
      simpa using Nat.mul_le_mul_right (ell - 1) (show 1 ≤ ell ^ k by omega)
    have hbound : ell ≤ 9 := by omega
    have heq : ell = 7 := by omega
    subst ell
    have hk : k = 0 := by
      by_contra hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [pow_succ] at hdegree
      have hp : 0 < 7 ^ j := pow_pos (by decide) _
      norm_num at hdegree
      nlinarith
    exact ⟨rfl, rfl, hk⟩
  all_goals norm_num [show Nat.totient 6 = 2 by decide,
    show Nat.totient 9 = 6 by decide, show Nat.totient 10 = 4 by decide,
    show Nat.totient 14 = 6 by decide, show Nat.totient 18 = 6 by decide] at hdegree
  all_goals nlinarith

/-- No two distinct surviving cyclotomic factors fit in rank eight. -/
theorem original_distinct_large_factors (d e : ℕ)
    (hd : d = 9 ∨ d = 10 ∨ d = 14)
    (he : e = 9 ∨ e = 10 ∨ e = 14) (hne : d ≠ e) :
    8 < d.totient + e.totient := by
  rcases hd with rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl <;>
      norm_num [show Nat.totient 9 = 6 by decide, show Nat.totient 10 = 4 by decide,
        show Nat.totient 14 = 6 by decide] at *

end Feit.E8CubicOriginalTorusPolynomialsR51
