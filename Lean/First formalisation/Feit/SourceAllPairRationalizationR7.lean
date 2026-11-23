import Feit.LeftCentralizerRationalizationR7
import Feit.SourceAllPairFrobeniusDefectsR7
import Feit.FiniteSpecialConjugatorRecognitionR7

/-! Actual block-cycle Lang produces LEFT corrections in the SAME all-pair
centralizer whose corrected matrices are rational. This does not assert
pointwise source or character-series preservation after left multiplication. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceAllPairRationalizationR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open StandardUnitaryMatrixActionsR7 FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
open WeightCycleProductCoordinatesR7
namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (a*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "Point" => coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph) h
local notation "F0" => FiniteClassicalLangStatementR6.linearFrobenius F L n

local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam a hgraph

theorem left_fixed (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (hn : 0<n)
    (hLang : ∀ o : Orbits S W E hw,
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      LinearStatement (field F L (length S W E hw o)) L)
    (sigma : L≃+*L) (b : Bool) (y : SpecialLinearGroup (Fin n) L) (c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) Point=
      GeneralLinearGroup.scalar _ c*Point) :
    ∃l : M,F0 (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y := by
  exact LeftCentralizerRationalizationR7.exists_left_fixed M F0
    (standardAction F L d n lam W h hw hEquation)
    (standardAction_val F L d n lam W h hw hEquation)
    (lang F L d n lam W h hw hEquation hn hLang)
    (SpecialLinearGroup.toGL y)
    (SourceAllPairFrobeniusDefectsR7.Linear.commutator_mem F L d n lam h a hgraph hEquation sigma b y c hy)
end Linear
namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (a*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "Point" => coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph) h
local notation "F0" => StandardUnitaryFixedPointsR6.standardF F L n

local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "hw" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam a hgraph

theorem left_fixed (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
    (hn : 0<n)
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
    (sigma : L≃+*L) (b : Bool) (y : SpecialLinearGroup (Fin n) L) (c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) Point=
      GeneralLinearGroup.scalar _ c*Point) :
    ∃l : M,F0 (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y := by
  exact LeftCentralizerRationalizationR7.exists_left_fixed M F0
    (standardAction F L d n lam W h hw hEquation)
    (standardAction_val F L d n lam W h hw hEquation)
    (lang F L d n lam W h hw hEquation hn hEven hOdd)
    (SpecialLinearGroup.toGL y)
    (SourceAllPairFrobeniusDefectsR7.Unitary.commutator_mem F L d n lam h a hgraph hEquation sigma b y c hy)
end Unitary
end Feit.SourceAllPairRationalizationR7
