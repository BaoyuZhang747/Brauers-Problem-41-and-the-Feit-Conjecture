import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace consequences of coefficient returns

The conjugating matrices are actual units. The statements work in every finite
dimension, including arbitrary Clifford multiplicity, and do not assert the
existence of intertwiners. They supply the elementary trace calculation after
the manuscript has constructed an intertwining equation.
-/

namespace Feit

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {F : Type*} [Field F]

/-- An invertible intertwiner forces equal traces. -/
theorem trace_eq_of_intertwiner (A : (Matrix n n F)ˣ)
    {B C : Matrix n n F} (h : (A : Matrix n n F) * B = C * (A : Matrix n n F)) :
    Matrix.trace B = Matrix.trace C := by
  have hc : (A : Matrix n n F) * B * (↑A⁻¹ : Matrix n n F) = C := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  calc
    Matrix.trace B = Matrix.trace ((A : Matrix n n F) * B * (↑A⁻¹ : Matrix n n F)) :=
      (Matrix.trace_units_conj A B).symm
    _ = Matrix.trace C := congrArg Matrix.trace hc

/-- A scalar-twisted intertwining equation gives its literal trace identity. -/
theorem trace_eq_scalar_of_intertwiner (A : (Matrix n n F)ˣ)
    (a : F) {B C : Matrix n n F}
    (h : (A : Matrix n n F) * B = a • C * (A : Matrix n n F)) :
    Matrix.trace B = a * Matrix.trace C := by
  simpa only [Matrix.trace_smul, smul_eq_mul] using trace_eq_of_intertwiner A h

/-- Coefficient automorphisms commute with trace, so a coefficient return
produces the same scalar return on the corresponding character value. -/
theorem coefficient_trace_return (σ : F ≃+* F) (A : (Matrix n n F)ˣ)
    (a : F) (B : Matrix n n F)
    (h : (A : Matrix n n F) * B.map σ = a • B * (A : Matrix n n F)) :
    σ (Matrix.trace B) = a * Matrix.trace B := by
  rw [AddMonoidHom.map_trace]
  exact trace_eq_scalar_of_intertwiner A a h

end Matrices

/-- Cancelling the normal-character degree in a tensor-product trace preserves
the arbitrary multiplicity degree. This is the last scalar calculation for
the normalized centralizer restrictions in `red:compositum`. -/
theorem normalized_multiplicity_cancel {F : Type*} [Field F]
    (d a t m : F) (hd : d ≠ 0) :
    (d * (a * t)) / (d * m) = (a * t) / m :=
  mul_div_mul_left (a * t) m hd

/-- The two normal degrees may be different; a common scalar and multiplicity
give the same normalized value after both nonzero degrees are cancelled. -/
theorem normalized_common_scalar_eq {F : Type*} [Field F]
    (d e a t m : F) (hd : d ≠ 0) (he : e ≠ 0) :
    (d * (a * t)) / (d * m) = (e * (a * t)) / (e * m) := by
  rw [normalized_multiplicity_cancel d a t m hd,
    normalized_multiplicity_cancel e a t m he]

end Feit
