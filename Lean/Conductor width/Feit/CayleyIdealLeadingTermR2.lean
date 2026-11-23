import Feit.AllCharacteristicCayleyR2
import Mathlib.RingTheory.Ideal.Operations

/-! The Cayley transform is the identity to first order in an actual
two-sided ideal. The quadratic error is derived from the denominator
identity; no graded leading-term premise is used. -/

namespace Feit.AllCharacteristicCayleyR2

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- An exact quadratic error identity in the possibly noncommutative algebra. -/
theorem fraction_sub_self (δ : K) (x : A) (hx : IsNilpotent x) :
    fraction δ x - x = -(δ • (x * x)) * Ring.inverse (1 + δ • x) := by
  have hd := (hx.smul δ).isUnit_one_add
  calc
    _ = (x - x * (1 + δ • x)) * Ring.inverse (1 + δ • x) := by
      rw [sub_mul, Ring.mul_inverse_cancel_right _ _ hd]
      rfl
    _ = _ := by
      congr 1
      rw [mul_add, mul_one, mul_smul_comm]
      abel

/-- The error belongs to I squared by actual ideal multiplication and absorption. -/
theorem fraction_sub_self_mem_square (δ : K) (x : A) (hx : IsNilpotent x)
    (I : Ideal A) [I.IsTwoSided] (hxI : x ∈ I) : fraction δ x - x ∈ I ^ 2 := by
  rw [fraction_sub_self δ x hx]
  have hxx : x * x ∈ I ^ 2 := by
    simpa only [pow_two] using (Ideal.pow_mem_pow hxI 2)
  have hscalar : δ • (x * x) ∈ I ^ 2 := by
    rw [Algebra.smul_def]
    exact (I ^ 2).mul_mem_left _ hxx
  exact (I ^ 2).mul_mem_right _ ((I ^ 2).neg_mem hscalar)

/-- Literal first-order source congruence for c_delta(1+x). -/
theorem cayley_one_add_sub_mem_square (δ ε : K) (hsum : δ + ε = 1)
    (x : A) (hx : IsNilpotent x) (I : Ideal A) [I.IsTwoSided] (hxI : x ∈ I) :
    cayley δ ε (1 + x) - x ∈ I ^ 2 := by
  rw [cayley_eq_fraction δ ε hsum, add_sub_cancel_left]
  exact fraction_sub_self_mem_square δ x hx I hxI

theorem uncayley_sub_one_sub_mem_square (δ ε : K) (hsum : δ + ε = 1)
    (x : A) (hx : IsNilpotent x) (I : Ideal A) [I.IsTwoSided] (hxI : x ∈ I) :
    (uncayley δ ε x - 1) - x ∈ I ^ 2 := by
  rw [uncayley_eq_one_add_fraction δ ε hsum x hx, add_sub_cancel_left]
  exact fraction_sub_self_mem_square (-δ) x hx I hxI

/-- The first-order class is independent of the chosen trace-one coefficients. -/
theorem cayley_coefficients_congr_square (δ ε δ' ε' : K)
    (hsum : δ + ε = 1) (hsum' : δ' + ε' = 1)
    (x : A) (hx : IsNilpotent x) (I : Ideal A) [I.IsTwoSided] (hxI : x ∈ I) :
    cayley δ ε (1 + x) - cayley δ' ε' (1 + x) ∈ I ^ 2 := by
  have hdiff := (I ^ 2).sub_mem
    (cayley_one_add_sub_mem_square δ ε hsum x hx I hxI)
    (cayley_one_add_sub_mem_square δ' ε' hsum' x hx I hxI)
  have heq : (cayley δ ε (1 + x) - x) - (cayley δ' ε' (1 + x) - x) =
      cayley δ ε (1 + x) - cayley δ' ε' (1 + x) := by abel
  exact heq ▸ hdiff

end Feit.AllCharacteristicCayleyR2
