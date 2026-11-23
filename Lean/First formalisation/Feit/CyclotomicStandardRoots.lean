import Feit.CanonicalCyclicExtension

/-! Power compatibility for the literal exponential primitive roots used
in the manuscript. These equalities retain the prescribed root convention. -/

noncomputable section
namespace Feit.CanonicalCyclicExtension

theorem primitiveRoot_mul_pow_right (m n : ℕ) [NeZero m] [NeZero n] :
    primitiveRoot (m * n) ^ n = primitiveRoot m := by
  apply Subtype.ext
  change Complex.exp (2 * Real.pi * Complex.I / (m * n : ℕ)) ^ n =
    Complex.exp (2 * Real.pi * Complex.I / m)
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

theorem primitiveRoot_mul_pow_left (m n : ℕ) [NeZero m] [NeZero n] :
    primitiveRoot (m * n) ^ m = primitiveRoot n := by
  apply Subtype.ext
  change Complex.exp (2 * Real.pi * Complex.I / (m * n : ℕ)) ^ m =
    Complex.exp (2 * Real.pi * Complex.I / n)
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

theorem primitiveRoot_mul_power_relation (B F m j : ℕ) [NeZero B] [NeZero F] :
    (primitiveRoot (B * F) ^ j) ^ (F * m) = primitiveRoot B ^ (m * j) := by
  rw [pow_mul, pow_right_comm (primitiveRoot (B * F)) j F,
    primitiveRoot_mul_pow_right, ← pow_mul, Nat.mul_comm j m]

end Feit.CanonicalCyclicExtension
