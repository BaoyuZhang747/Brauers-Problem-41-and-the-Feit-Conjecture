import Feit.PositiveDivisiblePolynomialExtractionR31
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.GroupWithZero.Basic

/-! A finite shift of the complete integral-weight family. Repeated weights
remain separate summands, and no nonnegative-weight hypothesis is imposed. -/
noncomputable section
open scoped BigOperators
namespace Feit.FiniteLaurentCoefficientExtractionR32
set_option Elab.async false

variable {n : ℕ} (z c : Fin n → ℤ)

def shift : ℕ := Finset.univ.sup fun i => (z i).natAbs

theorem shift_nonneg (i : Fin n) : 0 ≤ (shift z : ℤ) + z i := by
  have hle : (z i).natAbs ≤ shift z := Finset.le_sup (f := fun i : Fin n => (z i).natAbs) (Finset.mem_univ i)
  have hcast : ((z i).natAbs : ℤ) ≤ (shift z : ℤ) := by exact_mod_cast hle
  have hlow : -(z i) ≤ ((z i).natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(z i)))
  exact neg_le_iff_add_nonneg.mp (hlow.trans hcast)

def shiftedPolynomial : Polynomial ℚ :=
  ∑ i, Polynomial.C (c i : ℚ) * Polynomial.X ^ ((shift z : ℤ) + z i).toNat

theorem shifted_eval (x : ℚ) (hx : x ≠ 0) :
    (shiftedPolynomial z c).eval x = x ^ shift z * ∑ i, (c i : ℚ) * x ^ z i := by
  simp only [shiftedPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hpow : x ^ ((shift z : ℤ) + z i).toNat = x ^ shift z * x ^ z i := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (shift_nonneg z i),
      zpow_add₀ hx, zpow_natCast]
  rw [hpow]
  ac_rfl

theorem shifted_coeff (j : ℕ) :
    (shiftedPolynomial z c).coeff (shift z + j) =
      ∑ i, if z i = (j : ℤ) then (c i : ℚ) else 0 := by
  rw [shiftedPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_C_mul_X_pow]
  have heq : shift z + j = ((shift z : ℤ) + z i).toNat ↔ z i = (j : ℤ) := by
    constructor
    · intro h
      have hc := congrArg (fun k : ℕ => (k : ℤ)) h
      rw [Int.natCast_add, Int.toNat_of_nonneg (shift_nonneg z i)] at hc
      exact (add_left_cancel hc).symm
    · intro h
      rw [h, ← Int.natCast_add, Int.toNat_natCast]
  simp only [heq]

/-- The selected coefficient is recovered from all weights at once, after the
same finite shift on both sides of every positive divisible evaluation. -/
theorem coeff_eq_of_laurent_evaluations
    (P : Polynomial ℚ) (q d : ℕ) (hq : 2 ≤ q) (hd : 0 < d)
    (hall : ∀ t : ℕ, 0 < t →
      (∑ i, (c i : ℚ) * ((q : ℚ) ^ (d * t)) ^ z i) =
        P.eval ((q : ℚ) ^ (d * t))) (j : ℕ) :
    (∑ i, if z i = (j : ℤ) then (c i : ℚ) else 0) = P.coeff j := by
  have hqpos : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hq
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hAP : shiftedPolynomial z c = Polynomial.X ^ shift z * P := by
    apply PositiveDivisiblePolynomialExtractionR31.eq_of_positive_divisible_evaluations
      _ _ q d hq hd
    intro t ht
    rw [shifted_eval z c _ (pow_ne_zero _ hq0), hall t ht]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← shifted_coeff z c j, hAP, Nat.add_comm (shift z) j,
    Polynomial.coeff_X_pow_mul]

#check shift_nonneg
#check shifted_eval
#check shifted_coeff
#check coeff_eq_of_laurent_evaluations

end Feit.FiniteLaurentCoefficientExtractionR32
