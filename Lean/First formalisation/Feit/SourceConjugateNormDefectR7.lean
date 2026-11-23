import Feit.ProjectiveSpecialImageR7
import Feit.ProjectiveSourceNormDefectR7
import Feit.MatrixGraphFieldScalarR7
import Feit.SourceConjugateCentralizerLangR7
import Feit.SourceLinearRationalProjectiveR6
import Feit.SourceUnitaryLangActionsR6
import Feit.ScalarLabelOrbitWeightsR6

/-! Norm-defect provenance in the SAME original rank and SAME Lang coordinate.
The source Frobenius fixedness, scalar compatibility, and determinant transport
are derived. The full scalar norm is retained, and membership in the literal
special-centralizer image is a conclusion rather than a supplied premise. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugateNormDefectR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CorrectedAutomorphismNormR6
open StandardUnitaryMatrixActionsR7 WeightCentralizerFixedDeterminantR7
open InnerTwistFixedCoordinatesR6

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

theorem coordinate_scalar (h : GeneralLinearGroup (Fin n) L) (c : Lˣ) :
    coordinate F L d n lam h (GeneralLinearGroup.scalar _ c)=GeneralLinearGroup.scalar _ c := by
  change MulAut.conj h (SourceLinearFixedReindexR6.reindexGL F L d n lam
    (GeneralLinearGroup.scalar _ c))=_
  rw [SourceLinearRationalProjectiveR6.reindex_scalar,MatrixFrobeniusScalarTorusR6.conjugation_scalar]

theorem coordinate_det (h : GeneralLinearGroup (Fin n) L)
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    GeneralLinearGroup.det (coordinate F L d n lam h g)=GeneralLinearGroup.det g := by
  change GeneralLinearGroup.det (h*SourceLinearFixedReindexR6.reindexGL F L d n lam g*h⁻¹)=_
  rw [map_mul,map_mul,map_inv,SourceLinearFixedReindexR6.reindexGL_det]
  simp only [mul_comm (GeneralLinearGroup.det h),mul_assoc,inv_mul_cancel,mul_one]

theorem coordinate_source_fixed (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*FiniteClassicalLangStatementR6.linearFrobenius F L n h=SourceLinearFixedReindexR6.permutation F L d n lam) :
    FiniteClassicalLangStatementR6.linearFrobenius F L n (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
      coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam) := by
  change FiniteClassicalLangStatementR6.linearFrobenius F L n
    (h*SourceLinearFixedReindexR6.reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam)*h⁻¹)=_
  rw [conjugation_intertwines _ _ h hEquation,
    ←SourceLinearFixedReindexR6.reindexGL_corrected,
    SourceLinearFrobeniusCentralizerR6.corrected_source_matrix]
  rfl

theorem defect (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*FiniteClassicalLangStatementR6.linearFrobenius F L n h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (sigma : L≃+*L) (b : Bool) (t : GeneralLinearGroup (Fin n) L)
    (y : SpecialLinearGroup (Fin n) L) (r : ℕ)
    (hroot : (MulAut.conj t*matrixAction L (I:=Fin n) sigma b)^r=FiniteClassicalLangStatementR6.linearFrobenius F L n)
    (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b))
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)) :
    orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r*
      coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)*
      (orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r)⁻¹=
        GeneralLinearGroup.scalar _ (orderedNorm (scalarAction L b sigma) z r)*
          coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam) ∧
    orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r∈
      image F L d n lam (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) h := by
  have hf := coordinate_source_fixed F L d n lam h hEquation
  constructor
  · exact ProjectiveSourceNormDefectR7.norm_conjugates (Fin n) L
      (MulAut.conj t*matrixAction L sigma b) _ (scalarAction L b sigma)
      (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t) r hroot _ _ z hf hs
  · apply ProjectiveSpecialImageR7.full_special_map _ (Fin n) L
      (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam)
      (matrix L (scalarFrobenius F L) d n lam) (coordinate F L d n lam h)
      (coordinate_scalar F L d n lam h) (coordinate_det F L d n lam h)
      (ScalarLabelOrbitWeightsR6.fullCentralizer_le L (scalarFrobenius F L) d n lam)
    · exact ProjectiveSourceNormDefectR7.norm_mem_full (Fin n) L
        (MulAut.conj t*matrixAction L sigma b) _ (scalarAction L b sigma)
        (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t) r hroot _ _ z hf hs
    · exact ProjectiveSourceNormDefectR7.norm_det_one (Fin n) L
        (MulAut.conj t*matrixAction L sigma b) (scalarAction L b sigma)
        (MatrixGraphFieldScalarR7.corrected_det _ L sigma b t) (SpecialLinearGroup.toGL y)
        (Units.ext y.property) r
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

theorem coordinate_scalar (h : GeneralLinearGroup (Fin n) L) (c : Lˣ) :
    coordinate F L d n lam h (GeneralLinearGroup.scalar _ c)=GeneralLinearGroup.scalar _ c := by
  change MulAut.conj h (SourceUnitaryFixedReindexR6.reindexGL F L d n lam
    (GeneralLinearGroup.scalar _ c))=_
  rw [SourceUnitaryLangActionsR6.reindexGL_scalar,MatrixFrobeniusScalarTorusR6.conjugation_scalar]

theorem coordinate_det (h : GeneralLinearGroup (Fin n) L)
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    GeneralLinearGroup.det (coordinate F L d n lam h g)=GeneralLinearGroup.det g := by
  change GeneralLinearGroup.det (h*SourceUnitaryFixedReindexR6.reindexGL F L d n lam g*h⁻¹)=_
  rw [map_mul,map_mul,map_inv,SourceUnitaryFixedReindexR6.reindexGL_det]
  simp only [mul_comm (GeneralLinearGroup.det h),mul_assoc,inv_mul_cancel,mul_one]

theorem coordinate_source_fixed (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*StandardUnitaryFixedPointsR6.standardF F L n h=SourceUnitaryFixedReindexR6.permutation F L d n lam) :
    StandardUnitaryFixedPointsR6.standardF F L n (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
      coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam) := by
  change StandardUnitaryFixedPointsR6.standardF F L n
    (h*SourceUnitaryFixedReindexR6.reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)*h⁻¹)=_
  rw [conjugation_intertwines _ _ h hEquation,
    ←SourceUnitaryFixedReindexR6.reindexGL_corrected,
    SourceUnitaryFrobeniusCentralizerR6.corrected_source_matrix]
  rfl

theorem defect (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*StandardUnitaryFixedPointsR6.standardF F L n h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (sigma : L≃+*L) (b : Bool) (t : GeneralLinearGroup (Fin n) L)
    (y : SpecialLinearGroup (Fin n) L) (r : ℕ)
    (hroot : (MulAut.conj t*matrixAction L (I:=Fin n) sigma b)^r=StandardUnitaryFixedPointsR6.standardF F L n)
    (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b))
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)) :
    orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r*
      coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)*
      (orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r)⁻¹=
        GeneralLinearGroup.scalar _ (orderedNorm (scalarAction L b sigma) z r)*
          coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam) ∧
    orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r∈
      image F L d n lam (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) h := by
  have hf := coordinate_source_fixed F L d n lam h hEquation
  constructor
  · exact ProjectiveSourceNormDefectR7.norm_conjugates (Fin n) L
      (MulAut.conj t*matrixAction L sigma b) _ (scalarAction L b sigma)
      (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t) r hroot _ _ z hf hs
  · apply ProjectiveSpecialImageR7.full_special_map _ (Fin n) L
      (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam)
      (matrix L (inverseFrobenius F L) d n lam) (coordinate F L d n lam h)
      (coordinate_scalar F L d n lam h) (coordinate_det F L d n lam h)
      (ScalarLabelOrbitWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam)
    · exact ProjectiveSourceNormDefectR7.norm_mem_full (Fin n) L
        (MulAut.conj t*matrixAction L sigma b) _ (scalarAction L b sigma)
        (MatrixGraphFieldScalarR7.corrected_scalar _ L sigma b t) r hroot _ _ z hf hs
    · exact ProjectiveSourceNormDefectR7.norm_det_one (Fin n) L
        (MulAut.conj t*matrixAction L sigma b) (scalarAction L b sigma)
        (MatrixGraphFieldScalarR7.corrected_det _ L sigma b t) (SpecialLinearGroup.toGL y)
        (Units.ext y.property) r
end Unitary
end Feit.SourceConjugateNormDefectR7
