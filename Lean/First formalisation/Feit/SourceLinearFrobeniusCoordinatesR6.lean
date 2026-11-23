import Feit.SourceLinearFrobeniusCentralizerR6
import Feit.FullProjectiveCentralizerTransportR6

/-! Literal index, entry and scalar formulas for the original corrected
linear Frobenius. They imply preservation of the SAME full projective
centralizer, without a rationality or action-comparison premise. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearFrobeniusCoordinatesR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelProjectiveCentralizerR6 SourceLinearFrobeniusCentralizerR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

theorem frobeniusIndex_eigenvalue (i : Index L (scalarFrobenius F L) d n lam) :
    eigenvalue L (scalarFrobenius F L) d n lam (frobeniusIndex F L d n lam i) =
      scalarFrobenius F L (eigenvalue L (scalarFrobenius F L) d n lam i) := by
  change 1 * scalarFrobenius F L (eigenvalue L (scalarFrobenius F L) d n lam i) = _
  rw [one_mul]

theorem corrected_entry (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L)
    (i j : Index L (scalarFrobenius F L) d n lam) :
    (corrected F L d n lam g).val i j = qFrobeniusEquiv F L
      (g.val ((frobeniusIndex F L d n lam).symm i) ((frobeniusIndex F L d n lam).symm j)) := rfl

theorem corrected_scalar (c : Lˣ) :
    corrected F L d n lam (GeneralLinearGroup.scalar _ c) =
      GeneralLinearGroup.scalar _ (scalarFrobenius F L c) := by
  apply Units.ext
  ext i j
  rw [corrected_entry]
  simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    rfl
  · have hp : (frobeniusIndex F L d n lam).symm i ≠ (frobeniusIndex F L d n lam).symm j :=
      fun h => hij ((frobeniusIndex F L d n lam).symm.injective h)
    simp only [Matrix.diagonal_apply_ne _ hp, Matrix.diagonal_apply_ne _ hij, map_zero]

theorem preserves_fullCentralizer (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    corrected F L d n lam g ∈ FullProjectiveCentralizerR6.fullCentralizer L _
      (matrix L (scalarFrobenius F L) d n lam) ↔
        g ∈ FullProjectiveCentralizerR6.fullCentralizer L _ (matrix L (scalarFrobenius F L) d n lam) := by
  have he := FullProjectiveCentralizerTransportR6.equiv_mem (corrected F L d n lam)
    (scalarFrobenius F L) (corrected_scalar F L d n lam) (matrix L (scalarFrobenius F L) d n lam) g
  rw [corrected_source_matrix] at he
  exact he

end Feit.SourceLinearFrobeniusCoordinatesR6
