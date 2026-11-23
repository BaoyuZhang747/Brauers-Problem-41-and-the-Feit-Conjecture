import Feit.CenteredScalarBlockProfilesR6
import Feit.MatrixEigenKernelExtensionR3

/-! The same original scalar-times-centralizer matrix over an extension field.
Every extension-field eigenvalue is covered, rather than only eigenvalues in
the base-field image. Nilpotence and all matrix coordinates are transported
from the actual factors. The optional primary-partition corollary uses only
the existing nilpotent-Jordan input, never a supplied class label or value. -/

noncomputable section
open scoped BigOperators Classical Matrix
set_option backward.isDefEq.respectTransparency false
universe v

namespace Feit.CenteredScalarBlockExtensionR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredLinearScalarElementR5 CenteredScalarCentralizerPairR6
open CenteredScalarFiberCoordinatesR5 WeightedZeroGradeBlocksR3
open CenteredScalarBlockProfilesR6 MatrixEigenKernelCoefficientsR3

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S) (L : Type v) [Field L] (e : K →+* L)

theorem mapped_block_profile (B : BlockProduct (color lengths s₀) K) (a : L) (r : ℕ) :
    profile ((blockEmbedding (color lengths s₀) K B).map e) a r =
      ∑ b, profile ((B b).map e) a r := by
  change profile (Matrix.reindex (WeightedZeroGradeBlocksR3.indexEquiv (color lengths s₀))
    (WeightedZeroGradeBlocksR3.indexEquiv (color lengths s₀))
      ((Matrix.blockDiagonal' B).map e)) a r = _
  rw [Matrix.blockDiagonal'_map B e e.map_zero,
    MatrixPrimaryReindexR3.profile_reindex, BlockDiagonalKernelProfilesR6.profile_blockDiagonal]

theorem mapped_fiber_nilpotent (u : ProductFirst K lengths s₀)
    (b : Weight (color lengths s₀)) :
    IsNilpotent
      (((fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val).map e - 1) := by
  have h := (fiber_nilpotent K lengths s₀ u b).map e.mapMatrix
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simpa only [map_sub, map_one, RingHom.mapMatrix_apply] using hn

theorem shifted_block_profile_embedding (x : Kˣ)
    (u : ProductFirst K lengths s₀) (a : L) (r : ℕ) :
    profile (((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val).map e) a r =
      ∑ b : Weight (color lengths s₀),
        if a = e (if b.val = 1 then (x : K) else 1) then
          profile (u b).val.val 1 r else 0 := by
  rw [shifted_block_matrix, mapped_block_profile]
  apply Finset.sum_congr rfl
  intro b _
  have hm : (fiberScalar K lengths s₀ x b •
      (fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val).map e =
      e (fiberScalar K lengths s₀ x b) •
        ((fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val).map e := by
    ext i j
    exact map_mul e _ _
  rw [hm, unipotent_profile_smul _ (mapped_fiber_nilpotent K lengths s₀ L e u b) _
    ((map_ne_zero e).mpr (fiberScalar_ne_zero K lengths s₀ x b))]
  have hp := MatrixEigenKernelExtensionR3.profile_embedding e
    (fiberFiltrationEquiv lengths s₀ K b 1 (by decide) (u b)).val.val 1 r
  rw [map_one] at hp
  rw [hp, fiber_profile]
  rfl

theorem shifted_profile_embedding_off (x : Kˣ)
    (u : ProductFirst K lengths s₀) (a : L) (hax : a ≠ e (x : K)) (ha1 : a ≠ 1)
    (r : ℕ) :
    profile (((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val).map e) a r = 0 := by
  rw [shifted_block_profile_embedding]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b.val = 1 <;> simp [hb, hax, ha1]

theorem shifted_primaryPartition_embedding_off
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v, v})
    (x : Kˣ) (u : ProductFirst K lengths s₀) (a : L)
    (hax : a ≠ e (x : K)) (ha1 : a ≠ 1) :
    MatrixPrimaryPartitionR3.primaryPartition hJordan
      (((scalarHom K lengths s₀ x * (blockHom K lengths s₀ u).val).val).map e) a = ⊥ := by
  apply (MatrixPrimarySupportR3.diagram_card_eq_zero _).mp
  rw [MatrixPrimaryPartitionR3.primaryPartition_card]
  exact shifted_profile_embedding_off K lengths s₀ L e x u a hax ha1 _

end Feit.CenteredScalarBlockExtensionR6
