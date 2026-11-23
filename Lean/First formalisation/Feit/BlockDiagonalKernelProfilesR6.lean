import Feit.MatrixEigenKernelCoefficientsR3
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Actual generalized eigen-kernels of a block diagonal matrix are the
product of the actual block kernels. This is a coordinate equivalence and
dimension calculation; it supplies no conjugacy-class or character data. -/

noncomputable section
namespace Feit.BlockDiagonalKernelProfilesR6
open MatrixEigenKernelCoefficientsR3
open scoped Matrix BigOperators

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S]
  {I : S → Type*} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]

theorem block_mulVec (B : ∀ s, Matrix (I s) (I s) K)
    (v : (Σ s, I s) → K) (s : S) (i : I s) :
    (Matrix.blockDiagonal' B *ᵥ v) ⟨s, i⟩ =
      (B s *ᵥ (fun j => v ⟨s, j⟩)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]

theorem mem_kernel_iff (B : ∀ s, Matrix (I s) (I s) K)
    (v : (Σ s, I s) → K) :
    v ∈ LinearMap.ker (Matrix.blockDiagonal' B).mulVecLin ↔
      ∀ s, (fun i => v ⟨s, i⟩) ∈ LinearMap.ker (B s).mulVecLin := by
  change (Matrix.blockDiagonal' B *ᵥ v = 0) ↔ _
  constructor
  · intro hv s
    change B s *ᵥ (fun i => v ⟨s, i⟩) = 0
    funext i
    rw [← block_mulVec B v s i]
    exact congrFun hv ⟨s, i⟩
  · intro hv
    funext ⟨s, i⟩
    rw [block_mulVec]
    exact congrFun (hv s) i

def kernelEquiv (B : ∀ s, Matrix (I s) (I s) K) :
    LinearMap.ker (Matrix.blockDiagonal' B).mulVecLin ≃ₗ[K]
      (∀ s, LinearMap.ker (B s).mulVecLin) where
  toFun v s := ⟨fun i => v.val ⟨s, i⟩, (mem_kernel_iff B v.val).mp v.property s⟩
  invFun f := ⟨fun i => (f i.1).val i.2, by
    apply (mem_kernel_iff B _).mpr
    intro s
    exact (f s).property⟩
  left_inv v := by apply Subtype.ext; funext i; rfl
  right_inv f := by funext s; apply Subtype.ext; rfl
  map_add' v w := rfl
  map_smul' a v := rfl

theorem finrank_kernel (B : ∀ s, Matrix (I s) (I s) K) :
    Module.finrank K (LinearMap.ker (Matrix.blockDiagonal' B).mulVecLin) =
      ∑ s, Module.finrank K (LinearMap.ker (B s).mulVecLin) := by
  rw [(kernelEquiv B).finrank_eq, Module.finrank_pi_fintype]

theorem shifted_power (B : ∀ s, Matrix (I s) (I s) K) (a : K) (r : ℕ) :
    (Matrix.blockDiagonal' B - a • 1) ^ r =
      Matrix.blockDiagonal' (fun s => (B s - a • 1) ^ r) := by
  rw [← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_smul,
    ← Matrix.blockDiagonal'_sub, ← Matrix.blockDiagonal'_pow]
  rfl

theorem profile_blockDiagonal (B : ∀ s, Matrix (I s) (I s) K) (a : K) (r : ℕ) :
    profile (Matrix.blockDiagonal' B) a r = ∑ s, profile (B s) a r := by
  unfold profile eigenKernel
  rw [shifted_power]
  exact finrank_kernel _

end Feit.BlockDiagonalKernelProfilesR6
