import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Algebra.Basic

/-! Explicit finite-polynomial denominator inverses for the all-characteristic
Cayley map in `uniform_staircases.tex`. The ambient ring can be noncommutative,
so this applies to actual matrices and endomorphism rings. -/

noncomputable section
namespace Feit.NilpotentGeometricInverseR2

variable {A : Type*} [Ring A]

/-- The inverse of one minus a nilpotent element is its finite geometric sum. -/
def geometricUnit (x : A) (n : ℕ) (hx : x ^ n = 0) : Aˣ where
  val := 1 - x
  inv := ∑ i ∈ Finset.range n, x ^ i
  val_inv := by rw [mul_neg_geom_sum, hx, sub_zero]
  inv_val := by rw [geom_sum_mul_neg, hx, sub_zero]

@[simp] theorem geometricUnit_val (x : A) (n : ℕ) (hx : x ^ n = 0) :
    (geometricUnit x n hx : A) = 1 - x := rfl

@[simp] theorem geometricUnit_inv (x : A) (n : ℕ) (hx : x ^ n = 0) :
    ((geometricUnit x n hx)⁻¹ : Aˣ) =
      (⟨∑ i ∈ Finset.range n, x ^ i, 1 - x,
        by rw [geom_sum_mul_neg, hx, sub_zero],
        by rw [mul_neg_geom_sum, hx, sub_zero]⟩ : Aˣ) := rfl

/-- The canonical ring inverse is the constructed finite polynomial. -/
theorem inverse_one_sub_eq_sum (x : A) (n : ℕ) (hx : x ^ n = 0) :
    Ring.inverse (1 - x) = ∑ i ∈ Finset.range n, x ^ i := by
  change Ring.inverse (geometricUnit x n hx : A) = _
  rw [Ring.inverse_unit]
  rfl

/-- A nilpotence witness supplies a finite polynomial, rather than an
assumed inverse identity. -/
theorem exists_inverse_polynomial (x : A) (hx : IsNilpotent x) :
    ∃ n : ℕ, x ^ n = 0 ∧ Ring.inverse (1 - x) = ∑ i ∈ Finset.range n, x ^ i := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, hn, inverse_one_sub_eq_sum x n hn⟩

variable {K : Type*} [CommRing K] [Algebra K A]

/-- The same exponent works after multiplication by a central coefficient. -/
theorem inverse_one_sub_smul_eq_sum (δ : K) (x : A) (n : ℕ) (hx : x ^ n = 0) :
    Ring.inverse (1 - δ • x) = ∑ i ∈ Finset.range n, (δ • x) ^ i := by
  apply inverse_one_sub_eq_sum
  rw [smul_pow, hx, smul_zero]

end Feit.NilpotentGeometricInverseR2
