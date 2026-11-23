import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Exact finite arithmetic on the two generic F4 Hecke character vectors and
three rational Fourier columns. The data retain all 25 rows in their original
order; the three columns are the source labels 31, 36 and 37. Their original
Hecke-word/Fourier interpretation is separately reviewed conditional background.
No polynomial identity, support reduction or cohomological conclusion is a premise. -/
noncomputable section
open scoped BigOperators
open Polynomial
namespace Feit.F4HeckeFourierPolynomialSumsR32
set_option Elab.async false

def w8Values : Fin 25 → Polynomial ℚ :=
  ![X ^ 6,
    -(X ^ 3),
    -(X ^ 3),
    1,
    0,
    0,
    0,
    0,
    0,
    -(X ^ 4),
    X ^ 3,
    X ^ 3,
    -(X ^ 2),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def w4Values : Fin 25 → Polynomial ℚ :=
  ![X ^ 12,
    X ^ 6,
    X ^ 6,
    1,
    2 * X ^ 9,
    2 * X ^ 3,
    2 * X ^ 9,
    2 * X ^ 3,
    4 * X ^ 6,
    -(3 * X ^ 8),
    -(3 * X ^ 6),
    -(3 * X ^ 6),
    -(3 * X ^ 4),
    2 * X ^ 6,
    2 * X ^ 6,
    4 * X ^ 6,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def fourier : Fin 25 → Fin 3 → ℚ :=
  ![![0, 0, 0],
    ![(-1 / 4), (-1 / 8), (1 / 8)],
    ![(-1 / 4), (-1 / 8), (1 / 8)],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![(1 / 4), (3 / 8), (1 / 8)],
    ![0, 0, 0],
    ![(1 / 4), (-1 / 8), (1 / 8)],
    ![(1 / 4), (-1 / 8), (1 / 8)],
    ![0, 0, 0],
    ![0, 0, (1 / 3)],
    ![0, (1 / 4), (1 / 12)],
    ![(1 / 4), (1 / 8), (1 / 24)],
    ![0, 0, 0],
    ![0, (1 / 4), (-1 / 4)],
    ![0, (1 / 4), (-1 / 4)],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![(-1 / 2), (-1 / 4), (-1 / 4)]]

theorem w8_minus_polynomial :
    (∑ i : Fin 25, C (fourier i 0) * w8Values i) = X ^ 3 := by
  apply Polynomial.ext
  intro n
  by_cases hn : n = 3 <;>
    norm_num [w8Values, fourier, Fin.sum_univ_succ, hn]

theorem w4_first_plus_polynomial :
    (∑ i : Fin 25, C (fourier i 1) * w4Values i) = 3 * X ^ 6 := by
  apply Polynomial.ext
  intro n
  by_cases hn : n = 6 <;>
    norm_num [w4Values, fourier, Fin.sum_univ_succ, hn]

theorem w4_second_plus_polynomial :
    (∑ i : Fin 25, C (fourier i 2) * w4Values i) = X ^ 6 := by
  have hcol (a b c : ℚ) : (![a, b, c] : Fin 3 → ℚ) 2 = c := rfl
  apply Polynomial.ext
  intro n
  by_cases hn : n = 6 <;>
    norm_num [w4Values, fourier, Fin.sum_univ_succ, hn, hcol]

end Feit.F4HeckeFourierPolynomialSumsR32
