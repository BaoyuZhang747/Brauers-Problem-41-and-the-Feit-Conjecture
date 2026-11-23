import Feit.MatrixPrimaryPartitionR3
import Feit.MatrixCommutingUnitKernelsR3

/-! Literal scalar multiplication transports the generalized eigen-kernel,
its dimension and the actual primary partition. The proof uses an invertible
commuting scalar matrix, including exponent zero and empty matrix indices. -/

noncomputable section
universe u v
namespace Feit.MatrixEigenKernelScalarR6
open MatrixEigenKernelCoefficientsR3 MatrixCommutingUnitKernelsR3

variable {K : Type u} {I : Type v} [Field K] [Fintype I] [DecidableEq I]

theorem scalar_eigen_factor (M : Matrix I I K) (c a : K) :
    c • M - (c*a) • 1 = (c • (1 : Matrix I I K)) * (M - a • 1) := by
  simp only [smul_mul_assoc, one_mul, smul_sub, smul_smul]

theorem scalar_eigen_factor_commute (M : Matrix I I K) (c a : K) :
    Commute (c • (1 : Matrix I I K)) (M - a • 1) := by
  change (c • (1 : Matrix I I K)) * (M - a • 1) =
    (M - a • 1) * (c • (1 : Matrix I I K))
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem scalar_eigen_factor_isUnit (c : K) (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix I I K)) := by
  rw [Algebra.smul_def, mul_one]
  exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap K (Matrix I I K))

theorem eigenKernel_smul (M : Matrix I I K) (c : K) (hc : c ≠ 0)
    (a : K) (r : ℕ) :
    eigenKernel (c • M) (c*a) r = eigenKernel M a r := by
  unfold eigenKernel
  rw [scalar_eigen_factor]
  exact ker_unit_mul_pow_eq _ _ (scalar_eigen_factor_commute M c a)
    (scalar_eigen_factor_isUnit c hc) r

theorem profile_smul (M : Matrix I I K) (c : K) (hc : c ≠ 0)
    (a : K) (r : ℕ) : profile (c • M) (c*a) r = profile M a r := by
  unfold profile
  rw [eigenKernel_smul M c hc a r]

theorem primaryPartition_smul
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{u, max u v})
    (M : Matrix I I K) (c : K) (hc : c ≠ 0) (a : K) :
    MatrixPrimaryPartitionR3.primaryPartition hJordan (c • M) (c*a) =
      MatrixPrimaryPartitionR3.primaryPartition hJordan M a := by
  apply MatrixPrimaryPartitionR3.primaryPartition_eq_of_profiles
  exact profile_smul M c hc a

end Feit.MatrixEigenKernelScalarR6
