import Feit.MatrixEigenKernelInverseR3
import Feit.MatrixEigenKernelTransposeR3
import Feit.MatrixSimilarityKernelsR3
import Feit.MatrixGraphFrobeniusR3
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Actual generalized eigen-kernel profiles for form-twisted Frobenius.
The eigenvalue transformation is inverse after the coefficient automorphism.
Conjugation, transpose, inversion and coefficient transport are all derived
on the original matrices. No conjugacy classification is an input. -/

noncomputable section
namespace Feit.MatrixUnitaryEigenKernelFrobeniusR3
open MatrixEigenKernelCoefficientsR3 MatrixEigenKernelInverseR3
open MatrixEigenKernelTransposeR3 MatrixSimilarityKernelsR3 MatrixGraphFrobeniusR3

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem profile_twisted (σ : K ≃+* K) (H u : (Matrix I I K)ˣ)
    (a : K) (ha : a ≠ 0) (k : ℕ) :
    profile (twisted σ H u).val (σ a)⁻¹ k = profile u.val a k := by
  rw [twisted_val]
  calc
    profile (H.inv * (u.inv.map σ).transpose * H.val) (σ a)⁻¹ k =
        profile (u.inv.map σ).transpose (σ a)⁻¹ k :=
      (generalized_kernel_finrank_conjugate H⁻¹ (u.inv.map σ).transpose (σ a)⁻¹ k).symm
    _ = profile (u.inv.map σ) (σ a)⁻¹ k := profile_transpose _ _ _
    _ = profile u.inv a⁻¹ k := by
      rw [← map_inv₀ σ a]
      exact profile_map σ u.inv a⁻¹ k
    _ = profile u.val a k := profile_inverse u a ha k

/-- Genuine inverse-coefficient automorphism of the scalar unit group. -/
def scalarTwist (σ : K ≃+* K) : Kˣ ≃* Kˣ :=
  (Units.mapEquiv σ.toMulEquiv).trans (MulEquiv.inv Kˣ)

@[simp] theorem scalarTwist_val (σ : K ≃+* K) (a : Kˣ) :
    (scalarTwist σ a : K) = (σ (a : K))⁻¹ := by
  change ((Units.mapEquiv σ.toMulEquiv a)⁻¹ : Kˣ).val = _
  rw [Units.val_inv_eq_inv_val]
  rfl

theorem profile_twisted_fixed (σ : K ≃+* K) (H u : (Matrix I I K)ˣ)
    (hu : twisted σ H u = u) (a : Kˣ) (k : ℕ) :
    profile u.val (scalarTwist σ a : K) k = profile u.val (a : K) k := by
  simpa only [hu, scalarTwist_val] using profile_twisted σ H u (a : K) a.ne_zero k

theorem profile_twisted_fixed_iterate (σ : K ≃+* K) (H u : (Matrix I I K)ˣ)
    (hu : twisted σ H u = u) (a : Kˣ) (k r : ℕ) :
    profile u.val (((scalarTwist σ : Kˣ → Kˣ)^[r] a : Kˣ) : K) k =
      profile u.val (a : K) k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', profile_twisted_fixed σ H u hu, ih]

theorem profile_twisted_fixed_symm (σ : K ≃+* K) (H u : (Matrix I I K)ˣ)
    (hu : twisted σ H u = u) (a : Kˣ) (k : ℕ) :
    profile u.val ((scalarTwist σ).symm a : K) k = profile u.val (a : K) k := by
  simpa only [MulEquiv.apply_symm_apply] using
    (profile_twisted_fixed σ H u hu ((scalarTwist σ).symm a) k).symm

/-- Constancy on the actual two-sided orbits of inverse Frobenius. -/
theorem profile_twisted_fixed_sameCycle (σ : K ≃+* K) (H u : (Matrix I I K)ˣ)
    (hu : twisted σ H u = u) (a b : Kˣ)
    (hab : Equiv.Perm.SameCycle (scalarTwist σ).toEquiv a b) (k : ℕ) :
    profile u.val (b : K) k = profile u.val (a : K) k := by
  obtain ⟨z, rfl⟩ := hab
  induction z using Int.induction_on with
  | zero => simp only [zpow_zero, Equiv.Perm.one_apply]
  | succ z ih =>
    rw [add_comm (z : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change profile u.val (scalarTwist σ _ : K) k = _
    rw [profile_twisted_fixed σ H u hu, ih]
  | pred z ih =>
    rw [sub_eq_add_neg, add_comm (-(z : ℤ)) (-1), zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    change profile u.val ((scalarTwist σ).symm _ : K) k = _
    rw [profile_twisted_fixed_symm σ H u hu, ih]

end Feit.MatrixUnitaryEigenKernelFrobeniusR3
