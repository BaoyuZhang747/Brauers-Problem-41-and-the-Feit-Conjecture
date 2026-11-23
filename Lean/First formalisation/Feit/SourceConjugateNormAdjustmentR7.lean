import Feit.SourceConjugateNormDefectR7
import Feit.SubgroupPowerLangAdjustmentR7
import Feit.SemidirectFrobeniusRootR7

/-! SAME-source LEFT norm cancellation. Actual cycle-field Lang supplies the
subgroup Lang theorem, and source scalar stabilization supplies the FULL defect
membership. Neither power-Lang nor defect membership is assumed. The actual
corrected-action restriction square is kept explicit. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugateNormAdjustmentR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CorrectedAutomorphismNormR6
open StandardUnitaryMatrixActionsR7 WeightCentralizerFixedDeterminantR7
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
open WeightCycleProductCoordinatesR7 SemidirectFrobeniusRootR7

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam

theorem left_adjustment (hn : 0<n) (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*FiniteClassicalLangStatementR6.linearFrobenius F L n h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (sigma : L≃+*L) (b : Bool) (t : GeneralLinearGroup (Fin n) L)
    (y : SpecialLinearGroup (Fin n) L) (r : ℕ)
    (hroot : (MulAut.conj t*matrixAction L (I:=Fin n) sigma b)^r=FiniteClassicalLangStatementR6.linearFrobenius F L n)
    (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b))
      (coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))
    (tau : MulAut (image F L d n lam W h))
    (hsquare : ∀ a : image F L d n lam W h,(tau a).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b)) a.val)
    (hLang : ∀ o : Orbits S W E hw,
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      LinearStatement (field F L (length S W E hw o)) L)
    : ∃ l : image F L d n lam W h,
      orderedNorm (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b)) l.val r=
        (orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r)⁻¹ ∧
      orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
      FiniteClassicalLangStatementR6.linearFrobenius F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (MulAut.conj t*matrixAction L (I:=Fin n) sigma b))^r=
        element _ 1 (FiniteClassicalLangStatementR6.linearFrobenius F L n) := by
  have hdefect := (SourceConjugateNormDefectR7.Linear.defect F L d n lam
    h hEquation sigma b t y r hroot z hs).2
  have hLangM := lang F L d n lam W h hw hEquation hn hLang
  obtain ⟨l,hl,hnorm⟩ := SubgroupPowerLangAdjustmentR7.exists_left_adjustment
    (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (FiniteClassicalLangStatementR6.linearFrobenius F L n)
    r hroot (SpecialLinearGroup.toGL y) (image F L d n lam W h) tau
    (standardAction F L d n lam W h hw hEquation) hsquare
    (standardAction_val F L d n lam W h hw hEquation) hdefect hLangM
  exact ⟨l,hl,hnorm,OrderedNormLeftAdjustmentR7.norm_one_fixed _ _ r hroot _ hnorm,
    (power_eq_iff_norm_one _ _ _ r hroot _).mpr hnorm⟩
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam

theorem left_adjustment (hn : 0<n) (h : GeneralLinearGroup (Fin n) L)
    (hEquation : h⁻¹*StandardUnitaryFixedPointsR6.standardF F L n h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (sigma : L≃+*L) (b : Bool) (t : GeneralLinearGroup (Fin n) L)
    (y : SpecialLinearGroup (Fin n) L) (r : ℕ)
    (hroot : (MulAut.conj t*matrixAction L (I:=Fin n) sigma b)^r=StandardUnitaryFixedPointsR6.standardF F L n)
    (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b))
      (coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))
    (tau : MulAut (image F L d n lam W h))
    (hsquare : ∀ a : image F L d n lam W h,(tau a).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b)) a.val)
    (hEven : ∀ o : Orbits S W E hw, Even (length S W E hw o) →
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      LinearStatement (field F L (length S W E hw o)) L)
    (hOdd : ∀ o : Orbits S W E hw, Odd (length S W E hw o) →
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      UnitaryStatement (field F L (length S W E hw o)) L)
    : ∃ l : image F L d n lam W h,
      orderedNorm (MulAut.conj (SpecialLinearGroup.toGL y)*(MulAut.conj t*matrixAction L (I:=Fin n) sigma b)) l.val r=
        (orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (SpecialLinearGroup.toGL y) r)⁻¹ ∧
      orderedNorm (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
      StandardUnitaryFixedPointsR6.standardF F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (MulAut.conj t*matrixAction L (I:=Fin n) sigma b))^r=
        element _ 1 (StandardUnitaryFixedPointsR6.standardF F L n) := by
  have hdefect := (SourceConjugateNormDefectR7.Unitary.defect F L d n lam
    h hEquation sigma b t y r hroot z hs).2
  have hLangM := lang F L d n lam W h hw hEquation hn hEven hOdd
  obtain ⟨l,hl,hnorm⟩ := SubgroupPowerLangAdjustmentR7.exists_left_adjustment
    (MulAut.conj t*matrixAction L (I:=Fin n) sigma b) (StandardUnitaryFixedPointsR6.standardF F L n)
    r hroot (SpecialLinearGroup.toGL y) (image F L d n lam W h) tau
    (standardAction F L d n lam W h hw hEquation) hsquare
    (standardAction_val F L d n lam W h hw hEquation) hdefect hLangM
  exact ⟨l,hl,hnorm,OrderedNormLeftAdjustmentR7.norm_one_fixed _ _ r hroot _ hnorm,
    (power_eq_iff_norm_one _ _ _ r hroot _).mpr hnorm⟩
end Unitary
end Feit.SourceConjugateNormAdjustmentR7
