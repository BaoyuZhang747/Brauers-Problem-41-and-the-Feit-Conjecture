import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Actual generalized eigen-kernel profiles under coefficient automorphisms.
The equivalence is semilinear and is constructed by applying the field
automorphism to every vector coordinate. No Jordan classification or free
conjugacy-class label is used. -/

noncomputable section
namespace Feit.MatrixEigenKernelCoefficientsR3
open scoped Matrix

variable {K I : Type*} [Field K] [Fintype I]

local instance (σ : K ≃+* K) : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

local instance (σ : K ≃+* K) : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

def coefficientKernelEquiv (σ : K ≃+* K) (M : Matrix I I K) :
    LinearMap.ker M.mulVecLin ≃ₛₗ[σ.toRingHom]
      LinearMap.ker (M.map σ).mulVecLin where
  toFun v := ⟨fun i => σ (v.val i), by
    change (M.map σ) *ᵥ (σ ∘ v.val) = 0
    funext i
    erw [← RingHom.map_mulVec σ.toRingHom M v.val i]
    have hv : M *ᵥ v.val = 0 := v.property
    simp only [hv, Pi.zero_apply, map_zero]⟩
  invFun w := ⟨fun i => σ.symm (w.val i), by
    change M *ᵥ (σ.symm ∘ w.val) = 0
    funext i
    apply σ.injective
    erw [RingHom.map_mulVec σ.toRingHom M (σ.symm ∘ w.val) i]
    have hw : (M.map σ) *ᵥ w.val = 0 := w.property
    change (M.map σ *ᵥ (fun x => σ (σ.symm (w.val x)))) i = σ (0 : K)
    simp only [RingEquiv.apply_symm_apply, hw, Pi.zero_apply, map_zero]⟩
  left_inv v := by apply Subtype.ext; funext i; exact σ.symm_apply_apply (v.val i)
  right_inv w := by apply Subtype.ext; funext i; exact σ.apply_symm_apply (w.val i)
  map_add' v w := by apply Subtype.ext; funext i; exact σ.map_add (v.val i) (w.val i)
  map_smul' a v := by apply Subtype.ext; funext i; exact σ.map_mul a (v.val i)

theorem finrank_kernel_map (σ : K ≃+* K) (M : Matrix I I K) :
    Module.finrank K (LinearMap.ker M.mulVecLin) =
      Module.finrank K (LinearMap.ker (M.map σ).mulVecLin) := by
  let e := coefficientKernelEquiv σ M
  exact congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective (fun a v => e.map_smulₛₗ a v))

variable [DecidableEq I]

/-- The literal generalized eigen-kernel, using powers of `M - a I`. -/
def eigenKernel (M : Matrix I I K) (a : K) (k : ℕ) : Submodule K (I → K) :=
  LinearMap.ker ((M - a • 1) ^ k).mulVecLin

def profile (M : Matrix I I K) (a : K) (k : ℕ) : ℕ :=
  Module.finrank K (eigenKernel M a k)

theorem map_eigen_power (σ : K ≃+* K) (M : Matrix I I K) (a : K) (k : ℕ) :
    ((M - a • 1) ^ k).map σ = (M.map σ - σ a • 1) ^ k := by
  change σ.mapMatrix ((M - a • 1) ^ k) = _
  rw [map_pow, map_sub]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.map_apply, Matrix.smul_apply]
  · simp [Matrix.map_apply, Matrix.smul_apply, h]

def eigenKernelEquiv (σ : K ≃+* K) (M : Matrix I I K) (a : K) (k : ℕ) :
    eigenKernel M a k ≃ₛₗ[σ.toRingHom] eigenKernel (M.map σ) (σ a) k := by
  unfold eigenKernel
  rw [← map_eigen_power σ M a k]
  exact coefficientKernelEquiv σ ((M - a • 1) ^ k)

theorem profile_map (σ : K ≃+* K) (M : Matrix I I K) (a : K) (k : ℕ) :
    profile (M.map σ) (σ a) k = profile M a k := by
  unfold profile eigenKernel
  rw [← map_eigen_power σ M a k]
  exact (finrank_kernel_map σ ((M - a • 1) ^ k)).symm

theorem profile_fixed (σ : K ≃+* K) (M : Matrix I I K) (hM : M.map σ = M)
    (a : K) (k : ℕ) : profile M (σ a) k = profile M a k := by
  simpa only [hM] using profile_map σ M a k

theorem profile_iterate_fixed (σ : K ≃+* K) (M : Matrix I I K) (hM : M.map σ = M)
    (a : K) (k r : ℕ) : profile M ((σ : K → K)^[r] a) k = profile M a k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', profile_fixed σ M hM, ih]

end Feit.MatrixEigenKernelCoefficientsR3
