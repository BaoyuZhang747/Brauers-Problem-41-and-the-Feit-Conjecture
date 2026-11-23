import Feit.ProjectiveDiagonalCentralizerR6
import Feit.B3EightPrimeCentralizerR45

/-! Literal Gram blocks for the original eighth-root decomposition.
The isometry equation forces a nonzero Gram entry to pair reciprocal
exponents. The primitive4-part is therefore orthogonal to the residual
part, and each rational orbit {1,3} or {5,7} is totally isotropic.
No hyperbolic decomposition or chosen block map is an input or conclusion;
these are the original pairing deductions needed to construct them. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3EighthGramOrthogonalityR45
open Matrix
variable {K : Type*} [Field K]
  (zeta : Kˣ) (hzeta : orderOf zeta = 8)
  (e : Fin 7 → Fin 8) (gram : Matrix (Fin 7) (Fin 7) K)
  (hform : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)))ᵀ * gram *
    Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)) = gram)

include hzeta hform in
theorem reciprocal_of_nonzero (i j : Fin 7) (hn : gram i j ≠ 0) :
    e i + e j = 0 := by
  have hh := congrArg (fun a : Matrix (Fin 7) (Fin 7) K => a i j) hform
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  have heq : ((zeta ^ (e i).val : Kˣ) : K) * ((zeta ^ (e j).val : Kˣ) : K) = 1 := by
    apply (mul_right_cancel₀ hn)
    calc
      _ = ((zeta ^ (e i).val : Kˣ) : K) * gram i j * ((zeta ^ (e j).val : Kˣ) : K) := by ring
      _ = gram i j := hh
      _ = 1 * gram i j := by rw [one_mul]
  have hu : zeta ^ ((e i).val + (e j).val) = 1 := by
    apply Units.ext
    simpa only [pow_add, Units.val_mul, Units.val_one] using heq
  have hd := orderOf_dvd_of_pow_eq_one hu
  rw [hzeta] at hd
  apply Fin.ext
  exact Nat.mod_eq_zero_of_dvd hd

include hzeta hform in
theorem entry_zero_of_not_reciprocal (i j : Fin 7) (h : e i + e j ≠ 0) :
    gram i j = 0 := by
  by_contra hn
  exact h (reciprocal_of_nonzero zeta hzeta e gram hform i j hn)

include hzeta hform in
theorem primitive_residual_orthogonal (i j : Fin 7)
    (hi : (e i).val % 2 = 1) (hj : (e j).val % 2 = 0) : gram i j = 0 := by
  apply entry_zero_of_not_reciprocal zeta hzeta e gram hform i j
  intro h
  have hv : ((e i).val + (e j).val) % 8 = 0 := congrArg Fin.val h
  have hli := (e i).isLt
  have hlj := (e j).isLt
  omega

include hzeta hform in
theorem first_orbit_isotropic (i j : Fin 7)
    (hi : e i = 1 ∨ e i = 3) (hj : e j = 1 ∨ e j = 3) : gram i j = 0 := by
  apply entry_zero_of_not_reciprocal zeta hzeta e gram hform i j
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;> decide

include hzeta hform in
theorem reciprocal_orbit_isotropic (i j : Fin 7)
    (hi : e i = 5 ∨ e i = 7) (hj : e j = 5 ∨ e j = 7) : gram i j = 0 := by
  apply entry_zero_of_not_reciprocal zeta hzeta e gram hform i j
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;> decide

end Feit.B3EighthGramOrthogonalityR45
