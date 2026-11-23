import Feit.ActualJordanModelUniquenessR3
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Literal matrix-unit conjugation preserves all generalized eigen-kernel
dimensions, by the actual invertible linear coordinate change. -/

noncomputable section
namespace Feit.MatrixSimilarityKernelsR3
open scoped Matrix
open PowerKernelSimilarityR3 ActualJordanModelUniquenessR3

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def unitLinearEquiv (u : (Matrix I I K)ˣ) : (I → K) ≃ₗ[K] (I → K) :=
  (Matrix.GeneralLinearGroup.toLin u).toLinearEquiv

@[simp] theorem unitLinearEquiv_apply (u : (Matrix I I K)ˣ) (v : I → K) :
    unitLinearEquiv u v = u.val *ᵥ v := rfl

theorem unit_intertwines (u : (Matrix I I K)ˣ) (A B : Matrix I I K)
    (h : u.val * A = B * u.val) (v : I → K) :
    unitLinearEquiv u (A.mulVecLin v) = B.mulVecLin (unitLinearEquiv u v) := by
  change u.val *ᵥ (A *ᵥ v) = B *ᵥ (u.val *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

theorem conjugate_intertwines (u : (Matrix I I K)ˣ) (A : Matrix I I K) (v : I → K) :
    unitLinearEquiv u (A.mulVecLin v) =
      (u.val * A * (u⁻¹).val).mulVecLin (unitLinearEquiv u v) := by
  apply unit_intertwines
  simp [mul_assoc]

theorem generalized_kernel_finrank_conjugate (u : (Matrix I I K)ˣ)
    (A : Matrix I I K) (a : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((A - a • 1) ^ k).mulVecLin) =
      Module.finrank K (LinearMap.ker (((u.val * A * (u⁻¹).val) - a • 1) ^ k).mulVecLin) := by
  have h := eigenspace_power_ker_eq (unitLinearEquiv u) A.mulVecLin
    (u.val * A * (u⁻¹).val).mulVecLin (conjugate_intertwines u A) a k
  have he (M : Matrix I I K) : (M - a • 1).mulVecLin = M.mulVecLin - a • LinearMap.id := by
    ext v i
    simp
  rw [ActualJordanModelUniquenessR3.mulVecLin_pow K (A - a • 1) k,
    ActualJordanModelUniquenessR3.mulVecLin_pow K (u.val * A * (u⁻¹).val - a • 1) k,
    he, he]
  exact h

theorem string_model_conjugate {S : Type*} [Fintype S] [DecidableEq S]
    (u : (Matrix I I K)ˣ) (A : Matrix I I K) (lengths : S → ℕ)
    (h : HasStringModel K A.mulVecLin lengths) :
    HasStringModel K (u.val * A * (u⁻¹).val).mulVecLin lengths :=
  model_preserved_by_similarity K A.mulVecLin (u.val * A * (u⁻¹).val).mulVecLin
    (unitLinearEquiv u) (conjugate_intertwines u A) lengths h

end Feit.MatrixSimilarityKernelsR3
