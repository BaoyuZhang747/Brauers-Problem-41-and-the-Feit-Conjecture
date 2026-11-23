import Feit.BlockDiagonalKernelProfilesR6
import Feit.MatrixEigenKernelScalarR6
import Feit.CenteredScalarCentralizerPairR6
import Feit.MatrixPrimaryReindexR3
import Feit.UnipotentPrimaryPartitionR3

/-! Generalized eigen-kernel profiles of the exact source scalar times the
actual centered centralizer blocks. Each block is genuinely unipotent by its
positive filtration membership. No primary label, character value, allocation
coefficient or nonzero pairing is supplied. This is the class-data dependency
at uniform_staircases.tex155--162, not the Green-to-allocation identity. -/

noncomputable section
open scoped BigOperators Classical Matrix
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredScalarBlockProfilesR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredLinearScalarElementR5 CenteredScalarCentralizerPairR6
open CenteredScalarFiberCoordinatesR5 WeightedZeroGradeBlocksR3
open MatrixEigenKernelCoefficientsR3

theorem unipotent_profile_smul {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (hA : IsNilpotent (A - 1)) (c : K) (hc : c ≠ 0)
    (a : K) (r : ℕ) :
    profile (c • A) a r = if a = c then profile A 1 r else 0 := by
  by_cases ha : a = c
  · subst a
    simpa using MatrixEigenKernelScalarR6.profile_smul A c hc 1 r
  · rw [if_neg ha]
    have he : c * (c⁻¹ * a) = a := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [← he, MatrixEigenKernelScalarR6.profile_smul A c hc]
    have hn : c⁻¹ * a ≠ 1 := by
      intro h
      apply ha
      rw [← he, h, mul_one]
    unfold profile
    rw [UnipotentPrimaryPartitionR3.eigenKernel_eq_bot A hA _ hn]
    exact finrank_bot K (I → K)

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)

def fiberScalar (x : Kˣ) (b : Weight (color lengths s₀)) : K :=
  if b.val = 1 then (x : K) else 1

theorem fiberScalar_ne_zero (x : Kˣ) (b : Weight (color lengths s₀)) :
    fiberScalar K lengths s₀ x b ≠ 0 := by
  unfold fiberScalar
  split_ifs
  · exact x.ne_zero
  · exact one_ne_zero

theorem scalar_fiber_matrix (x : Kˣ) (b : Weight (color lengths s₀)) :
    extract (color lengths s₀) K (scalarHom K lengths s₀ x).val b =
      fiberScalar K lengths s₀ x b • 1 := by
  ext i j
  have hi : i.val.1 = s₀ ↔ b.val = 1 := by
    simpa only [i.property] using (color_eq_one_iff lengths s₀ i.val).symm
  by_cases hij : i = j
  · subst j
    simp [extract, scalarHom_matrix, fiberScalar, Matrix.smul_apply, hi]
  · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    simp [extract, scalarHom_matrix, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, hij, hv]

theorem scalar_block_matrix (x : Kˣ) :
    (scalarHom K lengths s₀ x).val =
      blockEmbedding (color lengths s₀) K
        (fun b => fiberScalar K lengths s₀ x b • 1) := by
  have hg : (scalarHom K lengths s₀ x).val ∈ zeroGrade (color lengths s₀) K := by
    intro i j hij
    have hne : i ≠ j := fun h => hij (by simp [h])
    simp [scalarHom_matrix, Matrix.diagonal_apply, hne]
  rw [← blockEmbedding_extract (color lengths s₀) K _ hg]
  congr 1
  funext b
  exact scalar_fiber_matrix K lengths s₀ x b

theorem shifted_block_matrix (x : Kˣ) (u : ProductFirst K lengths s₀) :
    (scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val =
      blockEmbedding (color lengths s₀) K (fun b =>
        fiberScalar K lengths s₀ x b •
          (fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val) := by
  change (scalarHom K lengths s₀ x).val *
    blockEmbedding (color lengths s₀) K
      (fun b => (fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val) = _
  rw [scalar_block_matrix, ← map_mul]
  congr 1
  funext b
  change (fiberScalar K lengths s₀ x b •
    (1 : Matrix (Fiber (color lengths s₀) b) (Fiber (color lengths s₀) b) K)) * _ = _
  rw [smul_mul_assoc, one_mul]

theorem fiber_profile (u : ProductFirst K lengths s₀)
    (b : Weight (color lengths s₀)) (a : K) (r : ℕ) :
    profile (fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val a r =
      profile (u b).val.val a r := by
  exact MatrixPrimaryReindexR3.profile_reindex (fiberIndexEquiv lengths s₀ b) _ a r

theorem fiber_nilpotent (u : ProductFirst K lengths s₀)
    (b : Weight (color lengths s₀)) :
    IsNilpotent
      ((fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val - 1) :=
  WeightedMatrixFiltrationR2.isNilpotent_of_positive_filtration _ 1 (by decide) _
    (fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).property

theorem shifted_block_profile (x : Kˣ)
    (u : ProductFirst K lengths s₀) (a : K) (r : ℕ) :
    profile ((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val) a r =
      ∑ b : Weight (color lengths s₀),
        if a = (if b.val = 1 then (x : K) else 1) then
          profile (u b).val.val 1 r else 0 := by
  rw [shifted_block_matrix]
  change profile (Matrix.reindex (WeightedZeroGradeBlocksR3.indexEquiv (color lengths s₀))
    (WeightedZeroGradeBlocksR3.indexEquiv (color lengths s₀))
      (Matrix.blockDiagonal' (fun b => fiberScalar K lengths s₀ x b •
        (fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val))) a r = _
  rw [MatrixPrimaryReindexR3.profile_reindex, BlockDiagonalKernelProfilesR6.profile_blockDiagonal]
  apply Finset.sum_congr rfl
  intro b _
  rw [unipotent_profile_smul _ (fiber_nilpotent K lengths s₀ u b) _
    (fiberScalar_ne_zero K lengths s₀ x b), fiber_profile]
  rfl

end Feit.CenteredScalarBlockProfilesR6
