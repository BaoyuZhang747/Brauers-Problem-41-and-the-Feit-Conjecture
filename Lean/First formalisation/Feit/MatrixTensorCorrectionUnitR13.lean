import Feit.MatrixTensorSwapR13

/-! Explicit units for the same tensor swap and correction. The inverse and
pure-tensor conjugation are calculated from the constructed elements. -/

noncomputable section
open TensorProduct
namespace Feit.MatrixTensorCorrectionUnitR13

open MatrixTensorSwapR13

variable (K : Type*) [CommSemiring K]
  (I : Type*) [Fintype I] [DecidableEq I]

def swapUnit : (Matrix I I K ⊗[K] Matrix I I K)ˣ where
  val := swap K I
  inv := swap K I
  val_inv := swap_mul_swap K I
  inv_val := swap_mul_swap K I

theorem right_factor_sq (R : Matrix I I K) (hR : R ^ 2 = 1) :
    ((1 : Matrix I I K) ⊗ₜ[K] R) * ((1 : Matrix I I K) ⊗ₜ[K] R) = 1 := by
  have hRR : R * R = 1 := by simpa only [pow_two] using hR
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hRR,
    ← Algebra.TensorProduct.one_def]

def correctionUnit (R : Matrix I I K) (hR : R ^ 2 = 1) :
    (Matrix I I K ⊗[K] Matrix I I K)ˣ where
  val := correction K I R
  inv := swap K I * ((1 : Matrix I I K) ⊗ₜ[K] R)
  val_inv := by
    change (((1 : Matrix I I K) ⊗ₜ[K] R) * swap K I) *
      (swap K I * ((1 : Matrix I I K) ⊗ₜ[K] R)) = 1
    calc
      _ = ((1 : Matrix I I K) ⊗ₜ[K] R) * (swap K I * swap K I) *
          ((1 : Matrix I I K) ⊗ₜ[K] R) := by simp only [mul_assoc]
      _ = 1 := by rw [swap_mul_swap, mul_one, right_factor_sq K I R hR]
  inv_val := by
    change (swap K I * ((1 : Matrix I I K) ⊗ₜ[K] R)) *
      (((1 : Matrix I I K) ⊗ₜ[K] R) * swap K I) = 1
    calc
      _ = swap K I *
          (((1 : Matrix I I K) ⊗ₜ[K] R) * ((1 : Matrix I I K) ⊗ₜ[K] R)) *
          swap K I := by simp only [mul_assoc]
      _ = 1 := by rw [right_factor_sq K I R hR, mul_one, swap_mul_swap]

theorem swapUnit_sq : swapUnit K I ^ 2 = 1 := by
  apply Units.ext
  change swap K I ^ 2 = 1
  simpa only [pow_two] using swap_mul_swap K I

theorem swapUnit_conjugate (x y : Matrix I I K) :
    (swapUnit K I).val * (x ⊗ₜ[K] y) * ((swapUnit K I)⁻¹).val = y ⊗ₜ[K] x :=
  swap_tmul_swap K I x y

theorem correctionUnit_pow_four (R : Matrix I I K) (hR : R ^ 2 = 1) :
    correctionUnit K I R hR ^ 4 = 1 := by
  apply Units.ext
  change correction K I R ^ 4 = 1
  exact correction_pow_four K I R hR

theorem correctionUnit_conjugate (R : Matrix I I K) (hR : R ^ 2 = 1)
    (x y : Matrix I I K) :
    (correctionUnit K I R hR).val * (x ⊗ₜ[K] y) *
      ((correctionUnit K I R hR)⁻¹).val = y ⊗ₜ[K] (R * x * R) := by
  change (((1 : Matrix I I K) ⊗ₜ[K] R) * swap K I) * (x ⊗ₜ[K] y) *
    (swap K I * ((1 : Matrix I I K) ⊗ₜ[K] R)) = _
  calc
    _ = ((1 : Matrix I I K) ⊗ₜ[K] R) *
        (swap K I * (x ⊗ₜ[K] y) * swap K I) *
        ((1 : Matrix I I K) ⊗ₜ[K] R) := by simp only [mul_assoc]
    _ = ((1 : Matrix I I K) ⊗ₜ[K] R) * (y ⊗ₜ[K] x) *
        ((1 : Matrix I I K) ⊗ₜ[K] R) := by rw [swap_tmul_swap]
    _ = y ⊗ₜ[K] (R * x * R) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]

theorem correctionUnit_fixed (R : Matrix I I K) (hR : R ^ 2 = 1) :
    (correctionUnit K I R hR).val * (correctionUnit K I R hR).val *
      ((correctionUnit K I R hR)⁻¹).val = (correctionUnit K I R hR).val := by
  rw [mul_assoc, Units.mul_inv, mul_one]

end Feit.MatrixTensorCorrectionUnitR13
