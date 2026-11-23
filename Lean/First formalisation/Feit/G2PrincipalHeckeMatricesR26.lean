import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The literal rational matrices in `g2.tex`, principal-series proof.
The group/flag-module/character-label and fixed-C6 attachments are separate.
No identification of a matrix module with an original G2 constituent is assumed. -/
namespace Feit.G2PrincipalHeckeMatricesR26
open scoped Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

def a (q ε : ℚ) : ℚ := (q - 1 + ε * q) / (q + 1)
def d (q ε : ℚ) : ℚ := q - 1 - a q ε
def lower (q ε : ℚ) : ℚ := a q ε * d q ε + q
def A (q : ℚ) : Mat := !![q, 0; 0, -1]
def B (q ε : ℚ) : Mat := !![a q ε, 1; lower q ε, d q ε]
def T (q ε : ℚ) : Mat := A q + B q ε - (q - 1) • 1

theorem A_quadratic (q : ℚ) : A q * A q = q • 1 + (q - 1) • A q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul] <;> ring

theorem B_quadratic (q ε : ℚ) : B q ε * B q ε = q • 1 + (q - 1) • B q ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, lower, d, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem B_trace (q ε : ℚ) : (B q ε).trace = q - 1 := by
  norm_num [Matrix.trace_fin_two, B, d] <;> ring

theorem B_det (q ε : ℚ) : (B q ε).det = -q := by
  norm_num [Matrix.det_fin_two, B, lower] <;> ring

theorem AB_trace (q ε : ℚ) (hq : q + 1 ≠ 0) :
    (A q * B q ε).trace = ε * q := by
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, A, B, d, a]
  field_simp [hq]
  ring

theorem interchange_left (q ε : ℚ) : T q ε * A q = B q ε * T q ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T, A, B, lower, d, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem interchange_right (q ε : ℚ) : T q ε * B q ε = A q * T q ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T, A, B, lower, d, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem interchange_square (q ε : ℚ) (hq : q + 1 ≠ 0) :
    T q ε * T q ε = ((2 + ε) * q) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T, A, B, lower, d, a, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hq] <;> ring

theorem interchange_det (q ε : ℚ) (hq : q + 1 ≠ 0) :
    (T q ε).det = -((2 + ε) * q) := by
  norm_num [Matrix.det_fin_two, T, A, B, lower, d, a,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hq]
  ring

theorem AB_cube (q ε : ℚ) (hq : q + 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) :
    (A q * B q ε) ^ 3 = (-ε * q ^ 3) • (1 : Mat) := by
  rcases hε with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, A, B, lower, d, a, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hq] <;> ring

theorem BA_cube (q ε : ℚ) (hq : q + 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) :
    (B q ε * A q) ^ 3 = (-ε * q ^ 3) • (1 : Mat) := by
  rcases hε with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, A, B, lower, d, a, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hq] <;> ring

theorem braid_six (q ε : ℚ) (hq : q + 1 ≠ 0) (hε : ε = 1 ∨ ε = -1) :
    (A q * B q ε) ^ 3 = (B q ε * A q) ^ 3 :=
  (AB_cube q ε hq hε).trans (BA_cube q ε hq hε).symm

theorem lower_positive (q ε : ℚ) (hq : 1 < q) (hε : ε = 1 ∨ ε = -1) :
    0 < lower q ε := by
  have hd : q + 1 ≠ 0 := by linarith
  have hq0 : 0 < q := by linarith
  rcases hε with rfl | rfl
  · have h : lower q 1 = 3 * q * (q ^ 2 - q + 1) / (q + 1) ^ 2 := by
      dsimp [lower, d, a]
      field_simp [hd]
      ring
    rw [h]
    have hp : 0 < q ^ 2 - q + 1 := by nlinarith [sq_nonneg (q - 1)]
    positivity
  · have h : lower q (-1) = q * (q ^ 2 + q + 1) / (q + 1) ^ 2 := by
      dsimp [lower, d, a]
      field_simp [hd]
      ring
    rw [h]
    positivity

theorem interchange_scalar_positive (q ε : ℚ) (hq : 0 < q)
    (hε : ε = 1 ∨ ε = -1) : 0 < (2 + ε) * q := by
  rcases hε with rfl | rfl <;> norm_num <;> positivity

end Feit.G2PrincipalHeckeMatricesR26
