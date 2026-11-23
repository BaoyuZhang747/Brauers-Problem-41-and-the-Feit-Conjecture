import Feit.F4CoxeterCoefficientRowsR30

/-! The scalar identities in the original rational-cuspidal argument.
The caller inserts its same embedded sqrt2, root alpha and ordinary two.
These arithmetic deductions supply no cohomology or character input. -/
noncomputable section
namespace Feit.F4RationalCuspidalScalarsR31

variable {K : Type*} [Field K]

theorem plus_power (two : K) (f m b : ℕ) (hmb : m * b = 2 * f) :
    (two ^ (3 * b)) ^ m = (two ^ f) ^ 6 := by
  simp only [← pow_mul]
  congr 1
  calc
    3 * b * m = 3 * (m * b) := by ring
    _ = 3 * (2 * f) := by rw [hmb]
    _ = f * 6 := by ring

theorem minus_power (r8 alpha two : K) (f m b : ℕ)
    (hmb : m * b = 2 * f) (hr8 : r8 ^ 2 = two)
    (halpha : alpha ^ (m * b) = -1) :
    (r8 ^ (3 * b) * alpha ^ b) ^ m = -((two ^ f) ^ 3) := by
  have he : 3 * b * m = 2 * (f * 3) := by
    calc
      3 * b * m = 3 * (m * b) := by ring
      _ = 3 * (2 * f) := by rw [hmb]
      _ = 2 * (f * 3) := by ring
  have hr : r8 ^ (3 * b * m) = (two ^ f) ^ 3 := by
    rw [he, pow_mul, hr8, pow_mul]
  have ha : alpha ^ (b * m) = -1 := by
    simpa only [Nat.mul_comm b m] using halpha
  rw [mul_pow, ← pow_mul, ← pow_mul, hr, ha, mul_neg_one]

theorem minus_ratio (r8 alpha : K) (b : ℕ) (hr8 : r8 ≠ 0)
    (sigma : K ≃+* K) (hfix : sigma r8 = r8) :
    sigma (r8 ^ (3 * b) * alpha ^ b) / (r8 ^ (3 * b) * alpha ^ b) =
      (sigma alpha / alpha) ^ b := by
  rw [map_mul, map_pow, map_pow, hfix, div_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hr8)

theorem odd_twist_power (alpha : K) (m b : ℕ) (hb : Odd b)
    (halpha : alpha ^ (m * b) = -1) :
    (-(alpha ^ m)) ^ b = 1 := by
  rw [hb.neg_pow, ← pow_mul, halpha, neg_neg]

theorem odd_twist_ratio (alpha : K) (m : ℕ) (sigma : K ≃+* K) :
    sigma (-(alpha ^ m)) / (-(alpha ^ m)) = (sigma alpha / alpha) ^ m := by
  rw [map_neg, map_pow, neg_div_neg_eq, div_pow]

end Feit.F4RationalCuspidalScalarsR31
