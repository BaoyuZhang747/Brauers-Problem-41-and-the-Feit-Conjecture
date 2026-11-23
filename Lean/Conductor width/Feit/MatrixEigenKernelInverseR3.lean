import Feit.MatrixEigenKernelCoefficientsR3
import Feit.MatrixCommutingUnitKernelsR3

/-! Inversion carries the generalized eigen-kernel at a nonzero scalar a
to the kernel at a inverse. The equality is on the original vector space,
proved by an actual invertible commuting factor. -/

noncomputable section
namespace Feit.MatrixEigenKernelInverseR3
open MatrixEigenKernelCoefficientsR3 MatrixCommutingUnitKernelsR3

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem inverse_eigen_factor (u : (Matrix I I K)ˣ) (a : K) (ha : a ≠ 0) :
    u.inv - a⁻¹ • 1 = ((-a⁻¹) • u.inv) * (u.val - a • 1) := by
  rw [mul_sub, smul_mul_assoc, u.inv_val, mul_smul_comm, mul_one, smul_smul]
  rw [mul_neg, mul_inv_cancel₀ ha]
  simp only [neg_smul, one_smul]
  abel

theorem inverse_eigen_factor_commute (u : (Matrix I I K)ˣ) (a : K) :
    Commute ((-a⁻¹) • u.inv) (u.val - a • 1) := by
  change ((-a⁻¹) • u.inv) * (u.val - a • 1) =
    (u.val - a • 1) * ((-a⁻¹) • u.inv)
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, u.inv_val,
    u.val_inv, mul_one, one_mul, smul_sub, smul_smul]
  rw [mul_comm a (-a⁻¹)]

theorem inverse_eigen_factor_isUnit (u : (Matrix I I K)ˣ) (a : K) (ha : a ≠ 0) :
    IsUnit ((-a⁻¹) • u.inv) := by
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero ha))).map
    (algebraMap K (Matrix I I K))).mul (u⁻¹).isUnit

theorem eigenKernel_inverse (u : (Matrix I I K)ˣ) (a : K) (ha : a ≠ 0) (k : ℕ) :
    eigenKernel u.inv a⁻¹ k = eigenKernel u.val a k := by
  unfold eigenKernel
  rw [inverse_eigen_factor u a ha]
  exact ker_unit_mul_pow_eq _ _ (inverse_eigen_factor_commute u a)
    (inverse_eigen_factor_isUnit u a ha) k

theorem profile_inverse (u : (Matrix I I K)ˣ) (a : K) (ha : a ≠ 0) (k : ℕ) :
    profile u.inv a⁻¹ k = profile u.val a k := by
  unfold profile
  rw [eigenKernel_inverse u a ha k]

end Feit.MatrixEigenKernelInverseR3
