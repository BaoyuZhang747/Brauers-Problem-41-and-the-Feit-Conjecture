import Feit.ScalarLabelNormDefectR7
import Feit.MatrixGraphFieldScalarR7
import Feit.SourceLinearFrobeniusCentralizerR6
import Feit.SourceUnitaryFrobeniusCentralizerR6

/-! Original GL/GU scalar-label source consumers. The actual corrected
Frobenius fixes the source matrix by the proved index permutation. Actual
graph/field words supply scalar and determinant covariance. Defect membership
is a conclusion; the exact root power and source-point scalar stabilization
are the remaining original-action joins. -/
noncomputable section
open scoped Classical
namespace Feit.SourceFrobeniusNormDefectR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CorrectedAutomorphismNormR6
open StandardUnitaryMatrixActionsR7 WeightCentralizerFixedDeterminantR7

namespace Linear
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

theorem defect (sigma : L≃+*L) (b : Bool)
    (t : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L)
    (y : SpecialLinearGroup (Index L (scalarFrobenius F L) d n lam) L)
    (r : ℕ)
    (hroot : (MulAut.conj t*matrixAction L (I:=Index L (scalarFrobenius F L) d n lam) sigma b)^r=
      SourceLinearFrobeniusCentralizerR6.corrected F L d n lam)
    (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Index L (scalarFrobenius F L) d n lam) sigma b))
      (matrix L (scalarFrobenius F L) d n lam)=
        GeneralLinearGroup.scalar _ z*matrix L (scalarFrobenius F L) d n lam) :
    orderedNorm (MulAut.conj t*matrixAction L (I:=Index L (scalarFrobenius F L) d n lam) sigma b) (SpecialLinearGroup.toGL y) r*
      matrix L (scalarFrobenius F L) d n lam*
      (orderedNorm (MulAut.conj t*matrixAction L (I:=Index L (scalarFrobenius F L) d n lam) sigma b) (SpecialLinearGroup.toGL y) r)⁻¹=
        GeneralLinearGroup.scalar _ (orderedNorm (scalarAction L b sigma) z r)*
          matrix L (scalarFrobenius F L) d n lam ∧
    orderedNorm (MulAut.conj t*matrixAction L (I:=Index L (scalarFrobenius F L) d n lam) sigma b) (SpecialLinearGroup.toGL y) r∈
      SpecialCentralizerImageLangR7.image (Index L (scalarFrobenius F L) d n lam)
        (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) L := by
  constructor
  · exact ScalarLabelNormDefectR7.scalar_norm L (scalarFrobenius F L) d n lam
      (MulAut.conj t*matrixAction L (I:=Index L (scalarFrobenius F L) d n lam) sigma b) _ (scalarAction L b sigma)
      (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t) r hroot y z
      (SourceLinearFrobeniusCentralizerR6.corrected_source_matrix F L d n lam) hs
  · exact ScalarLabelNormDefectR7.orbit_defect L (scalarFrobenius F L) d n lam
      (MulAut.conj t*matrixAction L (I:=Index L (scalarFrobenius F L) d n lam) sigma b) _ (scalarAction L b sigma)
      (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t)
      (MatrixGraphFieldScalarR7.corrected_det _ L sigma b t) r hroot y z
      (SourceLinearFrobeniusCentralizerR6.corrected_source_matrix F L d n lam) hs
end Linear

namespace Unitary
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

theorem defect (sigma : L≃+*L) (b : Bool)
    (t : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L)
    (y : SpecialLinearGroup (Index L (inverseFrobenius F L) d n lam) L)
    (r : ℕ)
    (hroot : (MulAut.conj t*matrixAction L (I:=Index L (inverseFrobenius F L) d n lam) sigma b)^r=
      SourceUnitaryFrobeniusCentralizerR6.corrected F L d n lam)
    (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Index L (inverseFrobenius F L) d n lam) sigma b))
      (matrix L (inverseFrobenius F L) d n lam)=
        GeneralLinearGroup.scalar _ z*matrix L (inverseFrobenius F L) d n lam) :
    orderedNorm (MulAut.conj t*matrixAction L (I:=Index L (inverseFrobenius F L) d n lam) sigma b) (SpecialLinearGroup.toGL y) r*
      matrix L (inverseFrobenius F L) d n lam*
      (orderedNorm (MulAut.conj t*matrixAction L (I:=Index L (inverseFrobenius F L) d n lam) sigma b) (SpecialLinearGroup.toGL y) r)⁻¹=
        GeneralLinearGroup.scalar _ (orderedNorm (scalarAction L b sigma) z r)*
          matrix L (inverseFrobenius F L) d n lam ∧
    orderedNorm (MulAut.conj t*matrixAction L (I:=Index L (inverseFrobenius F L) d n lam) sigma b) (SpecialLinearGroup.toGL y) r∈
      SpecialCentralizerImageLangR7.image (Index L (inverseFrobenius F L) d n lam)
        (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) L := by
  constructor
  · exact ScalarLabelNormDefectR7.scalar_norm L (inverseFrobenius F L) d n lam
      (MulAut.conj t*matrixAction L (I:=Index L (inverseFrobenius F L) d n lam) sigma b) _ (scalarAction L b sigma)
      (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t) r hroot y z
      (SourceUnitaryFrobeniusCentralizerR6.corrected_source_matrix F L d n lam) hs
  · exact ScalarLabelNormDefectR7.orbit_defect L (inverseFrobenius F L) d n lam
      (MulAut.conj t*matrixAction L (I:=Index L (inverseFrobenius F L) d n lam) sigma b) _ (scalarAction L b sigma)
      (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t)
      (MatrixGraphFieldScalarR7.corrected_det _ L sigma b t) r hroot y z
      (SourceUnitaryFrobeniusCentralizerR6.corrected_source_matrix F L d n lam) hs
end Unitary
end Feit.SourceFrobeniusNormDefectR7
