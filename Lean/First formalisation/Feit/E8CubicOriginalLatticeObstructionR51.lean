import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The original integral Phi14/Phi6 obstruction in the joint-torus proof.
The exact Bezout identity constructs the integral projection, before any
lattice decomposition is invoked. The rank-two even Gram determinant cannot
be one. The geometric rank, orthogonality and unimodularity applications are
separate same-lattice joins, never assumptions of the desired exclusion. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalLatticeObstructionR51
open Polynomial

theorem original_cyclotomic_fourteen :
    cyclotomic 14 ℤ = X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero 2 ℤ)
  rw [show 14 = 2 * 7 by rfl,
    ← cyclotomic_expand_eq_cyclotomic_mul (by decide : Nat.Prime 7) (by norm_num)]
  simp
  ring

theorem original_integral_bezout :
    cyclotomic 14 ℤ - (X ^ 4 - X) * cyclotomic 6 ℤ = 1 := by
  rw [original_cyclotomic_fourteen, cyclotomic_six]
  ring

theorem original_projection_polynomial :
    (cyclotomic 14 ℤ) ^ 2 - cyclotomic 14 ℤ =
      (X ^ 4 - X) * (cyclotomic 14 ℤ * cyclotomic 6 ℤ) := by
  rw [original_cyclotomic_fourteen, cyclotomic_six]
  ring

section IntegralProjection
variable {V : Type*} [AddCommGroup V] [Module ℤ V] (w : Module.End ℤ V)
  (hzero : aeval w (cyclotomic 14 ℤ * cyclotomic 6 ℤ) = 0)

include hzero in
theorem original_integral_projection :
    aeval w (cyclotomic 14 ℤ) * aeval w (cyclotomic 14 ℤ) =
      aeval w (cyclotomic 14 ℤ) := by
  have he := congrArg (aeval w) original_projection_polynomial
  rw [map_sub, map_pow, map_mul, hzero, mul_zero] at he
  exact sub_eq_zero.mp (by simpa only [pow_two] using he)

include hzero in
theorem original_integral_decomposition (v : V) :
    aeval w (cyclotomic 6 ℤ) (aeval w (cyclotomic 14 ℤ) v) = 0 ∧
    aeval w (cyclotomic 14 ℤ) (v - aeval w (cyclotomic 14 ℤ) v) = 0 ∧
    v = aeval w (cyclotomic 14 ℤ) v + (v - aeval w (cyclotomic 14 ℤ) v) := by
  have hqp : aeval w (cyclotomic 6 ℤ) * aeval w (cyclotomic 14 ℤ) = 0 := by
    rw [← map_mul, mul_comm]
    exact hzero
  have he := LinearMap.congr_fun (original_integral_projection w hzero) v
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Module.End.mul_apply, LinearMap.zero_apply] using LinearMap.congr_fun hqp v
  · rw [map_sub]
    simpa only [Module.End.mul_apply] using sub_eq_zero.mpr he.symm
  · abel

theorem original_projection_on_kernel (v : V)
    (hv : aeval w (cyclotomic 6 ℤ) v = 0) :
    aeval w (cyclotomic 14 ℤ) v = v := by
  have he := congrArg (aeval w) original_integral_bezout
  simp only [map_sub, map_mul, map_one] at he
  have hv' := LinearMap.congr_fun he v
  simpa only [LinearMap.sub_apply, Module.End.mul_apply, hv, map_zero,
    sub_zero, Module.End.one_apply] using hv'
end IntegralProjection

theorem original_even_rank_two_determinant_ne_one (a b c : ℤ) :
    4 * a * c - b ^ 2 ≠ 1 := by
  have hres : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  intro he
  have hm := congrArg (fun z : ℤ => z % 4) he
  rcases hres with h | h | h | h <;>
    norm_num [Int.sub_emod, Int.mul_emod, pow_two, h] at hm

theorem original_even_gram_det_ne_one (a b c : ℤ) :
    Matrix.det (!![2 * a, b; b, 2 * c] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 := by
  have he : Matrix.det (!![2 * a, b; b, 2 * c] : Matrix (Fin 2) (Fin 2) ℤ) =
      4 * a * c - b ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [he]
  exact original_even_rank_two_determinant_ne_one a b c

end Feit.E8CubicOriginalLatticeObstructionR51
