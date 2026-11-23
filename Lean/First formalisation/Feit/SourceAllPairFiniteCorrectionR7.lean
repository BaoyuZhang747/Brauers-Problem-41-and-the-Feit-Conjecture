import Feit.SourceAllPairRationalizationR7
import Feit.SourceAllPairFrobeniusDefectsR7
import Feit.FiniteSpecialConjugatorRecognitionR7

/-! Recognition of the SAME LEFT-corrected determinant-one matrix in ORIGINAL
finite SL/SU, retaining the actual quadratic embedding in the unitary case. This does not assert
pointwise source or character-series preservation after left multiplication. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceAllPairFiniteCorrectionR7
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

theorem finite_left (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam)
    (hn : 0<n)
    (hLang : ∀ o : Orbits S W E hw,
      letI : Finite (field F L (length S W E hw o)) := finite F L _ (length_pos S W E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S W E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S W E hw o))
      LinearStatement (field F L (length S W E hw o)) L)
    (sigma : L≃+*L) (b : Bool) (y : SpecialLinearGroup (Fin n) L) (c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) Point=
      GeneralLinearGroup.scalar _ c*Point) :
    ∃ (l : M) (v : SpecialLinearGroup (Fin n) F),
      FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)=
        l.val*SpecialLinearGroup.toGL y := by
  obtain ⟨l,hfixed⟩ := SourceAllPairRationalizationR7.Linear.left_fixed
    F L d n lam h a hgraph hEquation hn hLang sigma b y c hy
  have hMl : GeneralLinearGroup.det l.val=1 := by
    obtain ⟨t,ht,he⟩ := l.property
    rw [←he]
    change GeneralLinearGroup.det (coordinate F L d n lam h (SpecialLinearGroup.toGL t))=1
    rw [SourceConjugateNormDefectR7.Linear.coordinate_det]
    exact Units.ext t.property
  have hd : GeneralLinearGroup.det (l.val*SpecialLinearGroup.toGL y)=1 := by
    rw [map_mul,hMl,one_mul]
    exact Units.ext y.property
  let u : SpecialLinearGroup (Fin n) L := ⟨(l.val*SpecialLinearGroup.toGL y).val,congrArg Units.val hd⟩
  have hu : SpecialLinearGroup.toGL u=l.val*SpecialLinearGroup.toGL y := Units.ext rfl
  obtain ⟨v,hv⟩ := FiniteSpecialConjugatorRecognitionR7.linear_recognize F L n u (by rw [hu];exact hfixed)
  exact ⟨l,v,hv.trans hu⟩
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

theorem finite_left (K : Type) [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
    (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam)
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
    ∃ (l : M) (v : CenteredStandardSpecialUnitaryR3.standardSU F K hquad n),
      FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom v.val=l.val*SpecialLinearGroup.toGL y := by
  obtain ⟨l,hfixed⟩ := SourceAllPairRationalizationR7.Unitary.left_fixed
    F L d n lam h a hgraph hEquation hn hEven hOdd sigma b y c hy
  have hMl : GeneralLinearGroup.det l.val=1 := by
    obtain ⟨t,ht,he⟩ := l.property
    rw [←he]
    change GeneralLinearGroup.det (coordinate F L d n lam h (SpecialLinearGroup.toGL t))=1
    rw [SourceConjugateNormDefectR7.Unitary.coordinate_det]
    exact Units.ext t.property
  have hd : GeneralLinearGroup.det (l.val*SpecialLinearGroup.toGL y)=1 := by
    rw [map_mul,hMl,one_mul]
    exact Units.ext y.property
  let u : SpecialLinearGroup (Fin n) L := ⟨(l.val*SpecialLinearGroup.toGL y).val,congrArg Units.val hd⟩
  have hu : SpecialLinearGroup.toGL u=l.val*SpecialLinearGroup.toGL y := Units.ext rfl
  have hf : FiniteClassicalLangStatementR6.unitaryFrobenius F L n (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u := by
    change MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) (SpecialLinearGroup.toGL u))=SpecialLinearGroup.toGL u
    rw [←StandardUnitaryFixedPointsR6.standardF_apply,hu]
    exact hfixed
  obtain ⟨v,hv⟩ := FiniteSpecialConjugatorRecognitionR7.unitary_recognize F L n K hquad e u hf
  exact ⟨l,v,hv.trans hu⟩
end Unitary
end Feit.SourceAllPairFiniteCorrectionR7
