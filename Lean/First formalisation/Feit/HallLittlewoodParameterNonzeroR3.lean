import Feit.SpecializedHallLittlewoodBasisR3
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.Field.Basic

/-! The actual finite multiplicity normalization is positive at every real
rational parameter greater than -1. In particular it never vanishes at the
GL/GU parameters `(Q^d)⁻¹` when `1 < |Q|` and `0 < d`, including negative Q.
This is proved from the finite geometric factors of the fixed normalization;
no polynomiality, basis, or character statement is assumed. -/

noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodParameterNonzeroR3
open HallLittlewoodFractionR3 SpecializedHallLittlewoodBasisR3

theorem eval_qFactorial (t : ℚ) (m : ℕ) :
    parameterEvaluation t (qFactorial m) =
      ∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), t ^ k := by
  simp [qFactorial, parameterEvaluation]

theorem eval_qFactorial_pos (t : ℚ) (ht : -1 < t) (m : ℕ) :
    0 < parameterEvaluation t (qFactorial m) := by
  rw [eval_qFactorial]
  apply Finset.prod_pos
  intro j _
  exact geom_sum_pos' (by linarith) (Nat.succ_ne_zero j)

theorem eval_normalization_pos {n : ℕ} (t : ℚ) (ht : -1 < t) (μ : Fin n → ℕ) :
    0 < parameterEvaluation t (normalization μ) := by
  rw [normalization, map_prod]
  exact Finset.prod_pos fun a _ => eval_qFactorial_pos t ht (HallLittlewoodFractionR3.multiplicity μ a)

theorem eval_normalization_ne_zero {n : ℕ} (t : ℚ) (ht : -1 < t) (μ : Fin n → ℕ) :
    parameterEvaluation t (normalization μ) ≠ 0 :=
  ne_of_gt (eval_normalization_pos t ht μ)

theorem inverseParameter_abs_lt_one (Q : ℚ) (hQ : 1 < |Q|) (d : ℕ) (hd : 0 < d) :
    |(Q ^ d)⁻¹| < 1 := by
  rw [abs_inv, abs_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hQ (ne_of_gt hd))

theorem eval_normalization_orbit_pos {n : ℕ} (Q : ℚ) (hQ : 1 < |Q|)
    (d : ℕ) (hd : 0 < d) (μ : Fin n → ℕ) :
    0 < parameterEvaluation (Q ^ d)⁻¹ (normalization μ) :=
  eval_normalization_pos _ (abs_lt.mp (inverseParameter_abs_lt_one Q hQ d hd)).1 μ

theorem eval_normalization_orbit_ne_zero {n : ℕ} (Q : ℚ) (hQ : 1 < |Q|)
    (d : ℕ) (hd : 0 < d) (μ : Fin n → ℕ) :
    parameterEvaluation (Q ^ d)⁻¹ (normalization μ) ≠ 0 :=
  ne_of_gt (eval_normalization_orbit_pos Q hQ d hd μ)

/-- Both source signs are handled, including odd orbit degree at negative q. -/
theorem eval_normalization_positive_negative {n : ℕ} (q : ℚ) (hq : 1 < q)
    (d : ℕ) (hd : 0 < d) (μ : Fin n → ℕ) :
    0 < parameterEvaluation (q ^ d)⁻¹ (normalization μ) ∧
      0 < parameterEvaluation ((-q) ^ d)⁻¹ (normalization μ) := by
  have hqa : 1 < |q| := by rwa [abs_of_pos (lt_trans zero_lt_one hq)]
  exact ⟨eval_normalization_orbit_pos q hqa d hd μ,
    eval_normalization_orbit_pos (-q) (by simpa only [abs_neg] using hqa) d hd μ⟩

end Feit.HallLittlewoodParameterNonzeroR3
