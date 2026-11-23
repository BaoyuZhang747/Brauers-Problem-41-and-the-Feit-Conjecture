import Feit.E8CubicCodegreeArithmeticR51
import Mathlib.Data.Nat.Prime.Int

/-! Prime support of the SAME original natural codegree. All signed
cyclotomic factors are evaluated in integers, so no truncated natural
subtraction occurs. The codegree equality is the output of the retained
raw-degree/Jordan calculation. The defect-zero application is separate. -/
set_option Elab.async false
namespace Feit.E8CubicOriginalCodegreeSupportR51
open E8CubicCodegreeArithmeticR51

/-- Literal integral product Phi2 Phi3 Phi6 Phi12 Phi18. -/
def supportProduct (q : ℤ) : ℤ :=
  (q + 1) * (q ^ 2 + q + 1) * (q ^ 2 - q + 1) *
    (q ^ 4 - q ^ 2 + 1) * (q ^ 6 - q ^ 3 + 1)

/-- Move the proved rational codegree identity to integers without division. -/
theorem original_integer_codegree (q C : ℕ)
    (hC : (C : ℚ) = codegree q) :
    (C : ℤ) = 3 * (q : ℤ) ^ 112 * ((q : ℤ) + 1) ^ 2 *
      ((q : ℤ) ^ 2 + q + 1) ^ 2 * ((q : ℤ) ^ 2 - q + 1) ^ 4 *
      ((q : ℤ) ^ 4 - (q : ℤ) ^ 2 + 1) * ((q : ℤ) ^ 6 - (q : ℤ) ^ 3 + 1) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  exact hC

/-- The actual conductor prime residue excludes 3 and the original
characteristic power, including the harmless exponent-zero case. -/
theorem original_residue_exclusions (p ell f : ℕ)
    (hp : p.Prime) (hell : ell.Prime)
    (hpres : p % 3 = 2) (hellres : ell % 3 = 1) :
    ¬ell ∣ 3 ∧ ¬ell ∣ p ^ f := by
  constructor
  · intro hd
    have heq : 3 = ell := (Nat.prime_three.dvd_iff_eq hell.ne_one).mp hd
    rw [← heq] at hellres
    norm_num at hellres
  · intro hd
    have heq : p = ell := (hp.dvd_iff_eq hell.ne_one).mp (hell.dvd_of_dvd_pow hd)
    rw [heq] at hpres
    omega

/-- Every prime of the actual codegree outside 3q divides the displayed
integral cyclotomic product; the powers are removed by primality. -/
theorem original_prime_factor_support (ell q C : ℕ) (hell : ell.Prime)
    (h3 : ¬ell ∣ 3) (hq : ¬ell ∣ q)
    (hC : (C : ℚ) = codegree q) (hd : ell ∣ C) :
    (ell : ℤ) ∣ supportProduct q := by
  have hprime : Prime (ell : ℤ) := Nat.prime_iff_prime_int.mp hell
  have h3I : ¬(ell : ℤ) ∣ (3 : ℤ) := by exact_mod_cast h3
  have hqI : ¬(ell : ℤ) ∣ (q : ℤ) := by exact_mod_cast hq
  have hdI : (ell : ℤ) ∣ (C : ℤ) := by exact_mod_cast hd
  rw [original_integer_codegree q C hC] at hdI
  simp only [hprime.dvd_mul, hprime.dvd_pow_iff_dvd (by decide : 112 ≠ 0),
    hprime.dvd_pow_iff_dvd (by decide : 2 ≠ 0),
    hprime.dvd_pow_iff_dvd (by decide : 4 ≠ 0), h3I, hqI, false_or] at hdI
  simpa only [supportProduct, hprime.dvd_mul] using hdI

/-- The original characteristic/field exponent and conductor-prime residue
supply all exclusions needed for the same codegree support deduction. -/
theorem original_prime_power_support (p ell f C : ℕ)
    (hp : p.Prime) (hell : ell.Prime)
    (hpres : p % 3 = 2) (hellres : ell % 3 = 1)
    (hC : (C : ℚ) = codegree (p ^ f)) (hd : ell ∣ C) :
    (ell : ℤ) ∣ supportProduct (p ^ f : ℕ) := by
  obtain ⟨h3, hq⟩ := original_residue_exclusions p ell f hp hell hpres hellres
  have hC' : (C : ℚ) = codegree (p ^ f : ℕ) := by
    simpa only [Nat.cast_pow] using hC
  exact original_prime_factor_support ell (p ^ f) C hell h3 hq hC' hd

/-- Exclusion from the displayed product proves exclusion from the actual
codegree, to which the precise defect-zero theorem can then be applied. -/
theorem original_codegree_nondvd_of_product_nondvd (p ell f C : ℕ)
    (hp : p.Prime) (hell : ell.Prime)
    (hpres : p % 3 = 2) (hellres : ell % 3 = 1)
    (hC : (C : ℚ) = codegree (p ^ f))
    (hnot : ¬(ell : ℤ) ∣ supportProduct (p ^ f : ℕ)) : ¬ell ∣ C := by
  exact fun hd => hnot (original_prime_power_support p ell f C hp hell hpres hellres hC hd)

end Feit.E8CubicOriginalCodegreeSupportR51
