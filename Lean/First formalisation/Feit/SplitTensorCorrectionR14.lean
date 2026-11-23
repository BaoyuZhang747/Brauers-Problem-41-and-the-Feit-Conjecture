import Feit.MatrixTensorCorrectionUnitR13

/-! Transport the constructed matrix correction through an actual splitting
isomorphism. The same unit implements the prescribed tensor automorphism;
its fixedness is derived from that action on all pure tensors. -/
noncomputable section
open TensorProduct
namespace Feit.SplitTensorCorrectionR14

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]
  [Fintype I] [DecidableEq I]
variable (e : A ≃ₐ[K] Matrix I I K) (R : Aˣ) (hR : R ^ 2 = 1)

def tensorEquiv : A ⊗[K] A ≃ₐ[K] Matrix I I K ⊗[K] Matrix I I K :=
  Algebra.TensorProduct.congr e e

theorem tensorEquiv_tmul (x y : A) :
    tensorEquiv e (x ⊗ₜ[K] y) = e x ⊗ₜ[K] e y := rfl

include hR in
theorem matrix_sq : e R.val ^ 2 = 1 := by
  have hv : R.val ^ 2 = 1 := congrArg Units.val hR
  simpa only [map_pow, map_one] using congrArg e hv

def correctionUnit : (A ⊗[K] A)ˣ :=
  Units.map (tensorEquiv e).symm.toAlgHom.toMonoidHom
    (MatrixTensorCorrectionUnitR13.correctionUnit K I (e R.val) (matrix_sq e R hR))

theorem correctionUnit_map_val :
    tensorEquiv e (correctionUnit e R hR).val =
      (MatrixTensorCorrectionUnitR13.correctionUnit K I (e R.val) (matrix_sq e R hR)).val :=
  (tensorEquiv e).apply_symm_apply _

theorem correctionUnit_map_inv :
    tensorEquiv e ((correctionUnit e R hR)⁻¹).val =
      ((MatrixTensorCorrectionUnitR13.correctionUnit K I (e R.val) (matrix_sq e R hR))⁻¹).val :=
  (tensorEquiv e).apply_symm_apply _

theorem correctionUnit_sq :
    (correctionUnit e R hR).val ^ 2 = R.val ⊗ₜ[K] R.val := by
  apply (tensorEquiv e).injective
  rw [map_pow, correctionUnit_map_val, tensorEquiv_tmul]
  exact MatrixTensorSwapR13.correction_sq K I (e R.val)

theorem correctionUnit_pow_four : correctionUnit e R hR ^ 4 = 1 := by
  unfold correctionUnit
  rw [← map_pow, MatrixTensorCorrectionUnitR13.correctionUnit_pow_four, map_one]

theorem correctionUnit_conjugate (x y : A) :
    (correctionUnit e R hR).val * (x ⊗ₜ[K] y) * ((correctionUnit e R hR)⁻¹).val =
      y ⊗ₜ[K] (R.val * x * R.val) := by
  apply (tensorEquiv e).injective
  rw [map_mul, map_mul, correctionUnit_map_val, correctionUnit_map_inv,
    tensorEquiv_tmul, tensorEquiv_tmul,
    MatrixTensorCorrectionUnitR13.correctionUnit_conjugate, map_mul, map_mul]

theorem correctionUnit_alpha (alpha : A ⊗[K] A →ₐ[K] A ⊗[K] A)
    (halpha : ∀ x y : A, alpha (x ⊗ₜ[K] y) = y ⊗ₜ[K] (R.val * x * R.val))
    (z : A ⊗[K] A) :
    alpha z = (correctionUnit e R hR).val * z * ((correctionUnit e R hR)⁻¹).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | tmul x y => exact (halpha x y).trans (correctionUnit_conjugate e R hR x y).symm
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

theorem correctionUnit_alpha_fixed (alpha : A ⊗[K] A →ₐ[K] A ⊗[K] A)
    (halpha : ∀ x y : A, alpha (x ⊗ₜ[K] y) = y ⊗ₜ[K] (R.val * x * R.val)) :
    alpha (correctionUnit e R hR).val = (correctionUnit e R hR).val := by
  rw [correctionUnit_alpha e R hR alpha halpha, mul_assoc, Units.mul_inv, mul_one]

end Feit.SplitTensorCorrectionR14
