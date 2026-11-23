import Feit.CenteredScalarFiberCoordinatesR5
import Feit.CenteredUnitaryFiltrationR2

/-!
The actual scalar color fibers are centered string subfamilies with exactly
the inherited signed Hermitian form. Block insertion commutes with the proved
quadratic adjoint, hence unitary equations hold exactly componentwise. This is
the unitary geometry needed to construct the literal U1/U2 centralizer pair in
uniform_staircases.tex154--162 (shared unequal_staircases.tex282--290).
No connectedness, radical, Heisenberg character, or character value is assumed.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredUnitaryScalarBlocksR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 CenteredStringHermitianR2
open CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2
open WeightedZeroGradeBlocksR3 WeightedScalarBlockFiltrationR5
open MatrixWeightTracePairingR2 WeightedReversalHermitianR2 WeightedMatrixFiltrationR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

abbrev Matrices := ∀ a : Weight (color lengths s₀),
  SourceMatrix K (fiberLengths lengths s₀ a)

/-- Insert the genuine centered subfamily matrices into the original basis. -/
def blocksHom : Matrices K lengths s₀ →ₐ[K] SourceMatrix K lengths :=
  (blockEmbedding (color lengths s₀) K).comp
    (AlgEquiv.piCongrRight (fun a => fiberMatrixEquiv lengths s₀ K a)).toAlgHom

theorem blocksHom_injective : Function.Injective (blocksHom K lengths s₀) :=
  (blockEmbedding_injective (color lengths s₀) K).comp
    (AlgEquiv.piCongrRight (fun a => fiberMatrixEquiv lengths s₀ K a)).injective

theorem blocksHom_mem (B : Matrices K lengths s₀) :
    blocksHom K lengths s₀ B ∈ grade K (color lengths s₀) 0 :=
  blockEmbedding_mem (color lengths s₀) K _

theorem blocksHom_filtration_iff (t : ℤ) (B : Matrices K lengths s₀) :
    blocksHom K lengths s₀ B ∈ filtration K (weights lengths) t ↔
      ∀ a, B a ∈ filtration K (weights (fiberLengths lengths s₀ a)) t := by
  change blockEmbedding (color lengths s₀) K
    (fun a => fiberMatrixEquiv lengths s₀ K a (B a)) ∈ filtration K (weights lengths) t ↔ _
  rw [blockEmbedding_filtration_iff]
  apply forall_congr'
  intro a
  exact CenteredSubfamilyCoordinatesR5.filtration_iff lengths
    (fiberPredicate lengths s₀ a) K t (B a)

@[simp] theorem blocksHom_entry (B : Matrices K lengths s₀)
    (a : Weight (color lengths s₀)) (i j : Index (fiberLengths lengths s₀ a)) :
    blocksHom K lengths s₀ B (fiberIndexEquiv lengths s₀ a i).val
      (fiberIndexEquiv lengths s₀ a j).val = B a i j := by
  change blockEmbedding (color lengths s₀) K
    (fun a => fiberMatrixEquiv lengths s₀ K a (B a))
      (fiberIndexEquiv lengths s₀ a i).val (fiberIndexEquiv lengths s₀ a j).val = _
  rw [blockEmbedding_fiber]
  exact CenteredSubfamilyCoordinatesR5.matrixEquiv_apply lengths
    (fiberPredicate lengths s₀ a) K (B a) i j

theorem sourceAdjoint_mem_color_grade (X : SourceMatrix K lengths)
    (hX : X ∈ grade K (color lengths s₀) 0) :
    sourceAdjoint F K hquad lengths X ∈ grade K (color lengths s₀) 0 := by
  intro i j hij
  have hrev : color lengths s₀ (reversal lengths j) -
      color lengths s₀ (reversal lengths i) ≠ 0 := by
    change color lengths s₀ j - color lengths s₀ i ≠ 0
    omega
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths),
    hX _ _ hrev, map_zero, mul_zero, zero_mul]

/-- The precise signs/scales are unchanged on each centered subfamily. -/
theorem adjoint_fiber_entry (B : Matrices K lengths s₀)
    (a : Weight (color lengths s₀)) (i j : Index (fiberLengths lengths s₀ a)) :
    sourceAdjoint F K hquad lengths (blocksHom K lengths s₀ B)
      (fiberIndexEquiv lengths s₀ a i).val (fiberIndexEquiv lengths s₀ a j).val =
        sourceAdjoint F K hquad (fiberLengths lengths s₀ a) (B a) i j := by
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths),
    sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive (fiberLengths lengths s₀ a))]
  change (coefficients F K hquad (fiberLengths lengths s₀ a)
      (reversal (fiberLengths lengths s₀ a) i))⁻¹ *
      QuadraticFiniteFieldTraceOneR2.sigma F K hquad
        (blocksHom K lengths s₀ B
          (fiberIndexEquiv lengths s₀ a (reversal (fiberLengths lengths s₀ a) j)).val
          (fiberIndexEquiv lengths s₀ a (reversal (fiberLengths lengths s₀ a) i)).val) *
      coefficients F K hquad (fiberLengths lengths s₀ a)
        (reversal (fiberLengths lengths s₀ a) j) = _
  rw [blocksHom_entry]

theorem sourceAdjoint_blocksHom (B : Matrices K lengths s₀) :
    sourceAdjoint F K hquad lengths (blocksHom K lengths s₀ B) =
      blocksHom K lengths s₀ (fun a =>
        sourceAdjoint F K hquad (fiberLengths lengths s₀ a) (B a)) := by
  have hg := sourceAdjoint_mem_color_grade F K hquad lengths s₀ _
    (blocksHom_mem K lengths s₀ B)
  rw [← blockEmbedding_extract (color lengths s₀) K _ hg]
  change blockEmbedding (color lengths s₀) K _ = blockEmbedding (color lengths s₀) K _
  congr 1
  funext a i j
  obtain ⟨i, rfl⟩ := (fiberIndexEquiv lengths s₀ a).surjective i
  obtain ⟨j, rfl⟩ := (fiberIndexEquiv lengths s₀ a).surjective j
  change sourceAdjoint F K hquad lengths (blocksHom K lengths s₀ B)
      (fiberIndexEquiv lengths s₀ a i).val (fiberIndexEquiv lengths s₀ a j).val = _
  rw [adjoint_fiber_entry]
  exact (CenteredSubfamilyCoordinatesR5.matrixEquiv_apply lengths
    (fiberPredicate lengths s₀ a) K _ i j).symm

/-- Literal two-sided unitary equations, proved on the original signed form. -/
theorem isHUnitary_blocksHom_iff (B : Matrices K lengths s₀) :
    IsHUnitary F K hquad lengths (blocksHom K lengths s₀ B) ↔
      ∀ a, IsHUnitary F K hquad (fiberLengths lengths s₀ a) (B a) := by
  unfold IsHUnitary
  rw [sourceAdjoint_blocksHom, ← map_mul, ← map_mul,
    ← map_one (blocksHom K lengths s₀),
    (blocksHom_injective K lengths s₀).eq_iff,
    (blocksHom_injective K lengths s₀).eq_iff]
  constructor
  · rintro ⟨hl, hr⟩ a
    exact ⟨congrFun hl a, congrFun hr a⟩
  · intro h
    exact ⟨funext (fun a => (h a).1), funext (fun a => (h a).2)⟩

end Feit.CenteredUnitaryScalarBlocksR6
