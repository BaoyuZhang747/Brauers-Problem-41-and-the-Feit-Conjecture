import Feit.MatrixEigenKernelCoefficientsR3
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Transposition preserves the actual generalized eigen-kernel dimensions.
The proof uses matrix rank and rank-nullity, not a Jordan classification. -/

noncomputable section
namespace Feit.MatrixEigenKernelTransposeR3
open MatrixEigenKernelCoefficientsR3
open scoped Matrix

variable {K I : Type*} [Field K] [Fintype I]

theorem finrank_kernel_transpose (M : Matrix I I K) :
    Module.finrank K (LinearMap.ker M.transpose.mulVecLin) =
      Module.finrank K (LinearMap.ker M.mulVecLin) := by
  have hM := M.mulVecLin.finrank_range_add_finrank_ker
  have hT := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at hM
  change M.transpose.rank + _ = _ at hT
  rw [Matrix.rank_transpose] at hT
  exact Nat.add_left_cancel (hT.trans hM.symm)

variable [DecidableEq I]

theorem profile_transpose (M : Matrix I I K) (a : K) (k : ℕ) :
    profile M.transpose a k = profile M a k := by
  unfold profile eigenKernel
  have h : (M.transpose - a • 1) ^ k = ((M - a • 1) ^ k).transpose := by
    simp only [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one]
  rw [h]
  exact finrank_kernel_transpose _

end Feit.MatrixEigenKernelTransposeR3
