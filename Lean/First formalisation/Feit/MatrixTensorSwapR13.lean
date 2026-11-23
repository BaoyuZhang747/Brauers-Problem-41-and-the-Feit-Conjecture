import Feit.SplitMatrixTensorR2
import Feit.MatrixPermutationConjugationR3

/-! The actual product-swap permutation, transported to the matrix tensor
algebra. Its square and pure-tensor action give the fourfold correction
from a square-one matrix. Constructing the Hecke matrix itself is separate. -/

noncomputable section
open TensorProduct
open scoped Kronecker
namespace Feit.MatrixTensorSwapR13

open SplitMatrixTensorR2 MatrixPermutationConjugationR3

variable (K : Type*) [CommSemiring K]
  (I : Type*) [Fintype I] [DecidableEq I]

def swap : Matrix I I K ⊗[K] Matrix I I K :=
  (matrixTensor K I I).symm
    (permutationUnit K (Equiv.prodComm I I)).val

theorem swap_matrix :
    matrixTensor K I I (swap K I) =
      (permutationUnit K (Equiv.prodComm I I)).val :=
  (matrixTensor K I I).apply_symm_apply _

theorem swap_permutation_inv :
    ((permutationUnit K (Equiv.prodComm I I))⁻¹).val =
      (permutationUnit K (Equiv.prodComm I I)).val := by
  rw [permutationUnit_inv_val, permutationUnit_val]
  rfl

theorem swap_mul_swap : swap K I * swap K I = 1 := by
  apply (matrixTensor K I I).injective
  simp only [map_mul, map_one, swap_matrix]
  calc
    (permutationUnit K (Equiv.prodComm I I)).val *
        (permutationUnit K (Equiv.prodComm I I)).val =
      (permutationUnit K (Equiv.prodComm I I)).val *
        ((permutationUnit K (Equiv.prodComm I I))⁻¹).val :=
      congrArg (fun z => (permutationUnit K (Equiv.prodComm I I)).val * z)
        (swap_permutation_inv K I).symm
    _ = 1 := Units.mul_inv _

theorem swap_tmul_swap (x y : Matrix I I K) :
    swap K I * (x ⊗ₜ[K] y) * swap K I = y ⊗ₜ[K] x := by
  apply (matrixTensor K I I).injective
  simp only [map_mul, swap_matrix, matrixTensor_tmul]
  calc
    (permutationUnit K (Equiv.prodComm I I)).val * (x ⊗ₖ y) *
        (permutationUnit K (Equiv.prodComm I I)).val =
      (permutationUnit K (Equiv.prodComm I I)).val * (x ⊗ₖ y) *
        ((permutationUnit K (Equiv.prodComm I I))⁻¹).val :=
      congrArg (fun z => (permutationUnit K (Equiv.prodComm I I)).val *
        (x ⊗ₖ y) * z) (swap_permutation_inv K I).symm
    _ = Matrix.reindex (Equiv.prodComm I I) (Equiv.prodComm I I) (x ⊗ₖ y) :=
      (reindex_eq_conjugation K (Equiv.prodComm I I) (x ⊗ₖ y)).symm
    _ = y ⊗ₖ x := by
      funext i j
      change x i.2 j.2 * y i.1 j.1 = y i.1 j.1 * x i.2 j.2
      exact mul_comm _ _

def correction (R : Matrix I I K) : Matrix I I K ⊗[K] Matrix I I K :=
  ((1 : Matrix I I K) ⊗ₜ[K] R) * swap K I

theorem correction_sq (R : Matrix I I K) :
    correction K I R ^ 2 = R ⊗ₜ[K] R := by
  rw [pow_two]
  change (((1 : Matrix I I K) ⊗ₜ[K] R) * swap K I) *
    (((1 : Matrix I I K) ⊗ₜ[K] R) * swap K I) = _
  calc
    _ = ((1 : Matrix I I K) ⊗ₜ[K] R) *
        (swap K I * ((1 : Matrix I I K) ⊗ₜ[K] R) * swap K I) := by
      simp only [mul_assoc]
    _ = ((1 : Matrix I I K) ⊗ₜ[K] R) * (R ⊗ₜ[K] (1 : Matrix I I K)) := by
      rw [swap_tmul_swap]
    _ = R ⊗ₜ[K] R := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem correction_pow_four (R : Matrix I I K) (hR : R ^ 2 = 1) :
    correction K I R ^ 4 = 1 := by
  have hRR : R * R = 1 := by simpa only [pow_two] using hR
  calc
    correction K I R ^ 4 = (correction K I R ^ 2) ^ 2 := by
      rw [← pow_mul]
    _ = (R ⊗ₜ[K] R) * (R ⊗ₜ[K] R) := by
      rw [correction_sq, pow_two]
    _ = (R * R) ⊗ₜ[K] (R * R) := Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
    _ = 1 := by rw [hRR, ← Algebra.TensorProduct.one_def]

end Feit.MatrixTensorSwapR13
