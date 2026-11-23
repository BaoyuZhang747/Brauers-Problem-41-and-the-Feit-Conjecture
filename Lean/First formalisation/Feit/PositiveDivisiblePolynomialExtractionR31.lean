import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Cast.Order

/-! Recover a rational polynomial from all positive divisible power evaluations.
In the original application A is the full finite chi-isotypic weight polynomial;
the common root and trace period have already been killed by the same divisor d.
This deduction neither supplies that trace identity nor replaces the full family
by a single selected eigenspace. -/
namespace Feit.PositiveDivisiblePolynomialExtractionR31
set_option Elab.async false

/-- All positive multiples of one positive iteration divisor determine the
entire polynomial when the natural evaluation base is at least two. -/
theorem eq_of_positive_divisible_evaluations
    (A P : Polynomial ℚ) (q d : ℕ) (hq : 2 ≤ q) (hd : 0 < d)
    (hall : ∀ t : ℕ, 0 < t → A.eval ((q : ℚ) ^ (d * t)) =
      P.eval ((q : ℚ) ^ (d * t))) : A = P := by
  have hinj : Function.Injective (fun n : ℕ => (q : ℚ) ^ (d * (n + 1))) := by
    intro m n h
    have hcast : ((q ^ (d * (m + 1)) : ℕ) : ℚ) =
        ((q ^ (d * (n + 1)) : ℕ) : ℚ) := by
      simpa only [Nat.cast_pow] using h
    have hnat := (Nat.cast_injective (R := ℚ)) hcast
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd
      (Nat.pow_right_injective hq hnat))
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem hinj
  intro n
  exact hall (n + 1) (Nat.succ_pos n)

/-- The selected coefficient is extracted only after the full polynomial
identity has been derived from the common family of evaluations. -/
theorem coeff_eq_of_positive_divisible_evaluations
    (A P : Polynomial ℚ) (q d : ℕ) (hq : 2 ≤ q) (hd : 0 < d)
    (hall : ∀ t : ℕ, 0 < t → A.eval ((q : ℚ) ^ (d * t)) =
      P.eval ((q : ℚ) ^ (d * t))) (j : ℕ) : A.coeff j = P.coeff j := by
  exact congrArg (fun Q : Polynomial ℚ => Q.coeff j)
    (eq_of_positive_divisible_evaluations A P q d hq hd hall)

#check eq_of_positive_divisible_evaluations
#check coeff_eq_of_positive_divisible_evaluations

end Feit.PositiveDivisiblePolynomialExtractionR31
