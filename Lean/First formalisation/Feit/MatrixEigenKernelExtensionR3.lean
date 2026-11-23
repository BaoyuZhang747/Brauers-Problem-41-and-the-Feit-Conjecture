import Feit.MatrixEigenKernelCoefficientsR3
import Feit.ScalarExtensionHom

/-! Actual finite matrix kernel dimensions under a field embedding. The
solution-space equivalence is scalar extension of the literal finite linear
system, not a semilinear bijection between the two ground vector spaces. -/

noncomputable section
namespace Feit.MatrixEigenKernelExtensionR3
open MatrixEigenKernelCoefficientsR3
open scoped Matrix

variable {K L I : Type*} [Field K] [Field L] [Fintype I]

theorem finrank_kernel_embedding (e : K →+* L) (A : Matrix I I K) :
    Module.finrank L (LinearMap.ker (A.map e).mulVecLin) =
      Module.finrank K (LinearMap.ker A.mulVecLin) := by
  letI : Algebra K L := e.toAlgebra
  apply finrank_finiteEquations_ker
  intro x
  ext i
  change ((A.map e) *ᵥ (fun j => e (x j))) i = e ((A *ᵥ x) i)
  exact (RingHom.map_mulVec e A x i).symm

variable [DecidableEq I]

theorem finrank_power_kernel_embedding (e : K →+* L) (A : Matrix I I K) (k : ℕ) :
    Module.finrank L (LinearMap.ker ((A.map e) ^ k).mulVecLin) =
      Module.finrank K (LinearMap.ker (A ^ k).mulVecLin) := by
  have he : (A.map e) ^ k = (A ^ k).map e := (map_pow e.mapMatrix A k).symm
  rw [he]
  exact finrank_kernel_embedding e (A ^ k)

theorem map_eigen_power (e : K →+* L) (A : Matrix I I K) (a : K) (k : ℕ) :
    ((A - a • 1) ^ k).map e = (A.map e - e a • 1) ^ k := by
  change e.mapMatrix ((A - a • 1) ^ k) = _
  rw [map_pow, map_sub]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.map_apply, Matrix.smul_apply]
  · simp [Matrix.map_apply, Matrix.smul_apply, h]

theorem profile_embedding (e : K →+* L) (A : Matrix I I K) (a : K) (k : ℕ) :
    profile (A.map e) (e a) k = profile A a k := by
  unfold profile eigenKernel
  rw [← map_eigen_power e A a k]
  exact finrank_kernel_embedding e ((A - a • 1) ^ k)

end Feit.MatrixEigenKernelExtensionR3
