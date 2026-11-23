import Feit.SourceUnitaryFrobeniusCentralizerR6

/-! The actual corrected inverse-q map preserves the full projective
centralizer of the SAME original source matrix. Scalar multipliers undergo
the literal inverse-q Frobenius, and the source matrix is already proved
fixed. This is a matrix-points statement; no rational descent or standard
GU identification is asserted. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryFrobeniusProjectiveR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteFieldFixedMatricesR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceUnitaryFrobeniusCentralizerR6
open FullProjectiveCentralizerR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

theorem corrected_scalar (c : Lˣ) :
    corrected F L d n lam (GeneralLinearGroup.scalar _ c) =
      GeneralLinearGroup.scalar _ (inverseFrobenius F L c) := by
  apply Units.ext
  ext i j
  rw [corrected_entry]
  change qFrobeniusEquiv F L
    (((GeneralLinearGroup.scalar _ c)⁻¹).val
      ((frobeniusIndex F L d n lam).symm j) ((frobeniusIndex F L d n lam).symm i)) = _
  rw [← map_inv]
  simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Units.val_inv_eq_inv_val, inverseFrobenius,
      MatrixUnitaryEigenKernelFrobeniusR3.scalarTwist_val, map_inv₀]
  · have hpre : (frobeniusIndex F L d n lam).symm j ≠
        (frobeniusIndex F L d n lam).symm i :=
      fun h => hij ((frobeniusIndex F L d n lam).symm.injective h).symm
    simp only [Matrix.diagonal_apply_ne _ hpre, Matrix.diagonal_apply_ne _ hij, map_zero]

theorem preserves_fullCentralizer
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    corrected F L d n lam g ∈ fullCentralizer L _
      (matrix L (inverseFrobenius F L) d n lam) ↔
    g ∈ fullCentralizer L _ (matrix L (inverseFrobenius F L) d n lam) := by
  rw [mem_fullCentralizer_iff, mem_fullCentralizer_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(inverseFrobenius F L).symm c, ?_⟩
    apply (corrected F L d n lam).injective
    simpa only [map_mul, corrected_source_matrix, corrected_scalar,
      MulEquiv.apply_symm_apply] using hc
  · rintro ⟨c, hc⟩
    refine ⟨inverseFrobenius F L c, ?_⟩
    simpa only [map_mul, corrected_source_matrix, corrected_scalar] using
      congrArg (corrected F L d n lam) hc

end Feit.SourceUnitaryFrobeniusProjectiveR6
