import Feit.MatrixPrimaryPartitionR3

/-! Canonical primary partitions survive an actual reindexing of the matrix
coordinates. The proof uses a concrete linear coordinate equivalence on the
full generalized power kernels. -/

noncomputable section
universe u v
namespace Feit.MatrixPrimaryReindexR3
open MatrixPrimaryPartitionR3 MatrixEigenKernelCoefficientsR3
open MatrixGeneralizedEigenNilpotentR3 NilpotentJordanBasisInputR3

variable {K : Type u} [Field K] {I J : Type v}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem profile_reindex (e : I ≃ J) (A : Matrix I I K) (a : K) (k : ℕ) :
    profile (Matrix.reindex e e A) a k = profile A a k := by
  let E := LinearEquiv.funCongrLeft K K e.symm
  have h (v : I → K) : E (A.mulVecLin v) = (Matrix.reindex e e A).mulVecLin (E v) := by
    rw [Matrix.mulVecLin_reindex]
    change E (A.mulVecLin v) = E (A.mulVecLin ((LinearEquiv.funCongrLeft K K e) (E v)))
    have hv : (LinearEquiv.funCongrLeft K K e) (E v) = v := by
      funext i
      change v (e.symm (e i)) = v i
      rw [e.symm_apply_apply]
    rw [hv]
  unfold profile eigenKernel
  rw [shifted_power_mulVecLin, shifted_power_mulVecLin]
  exact (PowerKernelSimilarityR3.eigenspace_power_ker_eq E _ _ h a k).symm

theorem primaryPartition_reindex (hJordan : NilpotentJordanBasisInput.{u, max u v})
    (e : I ≃ J) (A : Matrix I I K) (a : K) :
    primaryPartition hJordan (Matrix.reindex e e A) a = primaryPartition hJordan A a := by
  apply primaryPartition_eq_of_profiles
  exact profile_reindex e A a

end Feit.MatrixPrimaryReindexR3
