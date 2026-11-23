import Feit.SourceAllPairFiniteCorrectionR7
import Feit.MatrixPrimeFinitePairsR7
import Feit.SourceAllPairFrobeniusDefectsR7
import Feit.FiniteSpecialConjugatorRecognitionR7

/-! The SAME LEFT-corrected rational words commute with full Frobenius and
preserve the SAME all-pair centralizer. No source-point or series assertion. This does not assert
pointwise source or character-series preservation after left multiplication. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceAllPairRationalActionsR7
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

theorem rational_action (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam)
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
        l.val*SpecialLinearGroup.toGL y ∧
      Commute (MulAut.conj (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v))*matrixAction L (I:=Fin n) sigma b) F0 ∧
      ∀x,(MulAut.conj (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v))*matrixAction L (I:=Fin n) sigma b) x∈M ↔ x∈M := by
  obtain ⟨l,v,hv⟩ := SourceAllPairFiniteCorrectionR7.Linear.finite_left
    F L d n lam h a hgraph hEquation hn hLang sigma b y c hy
  have hfixed : F0 (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v))=FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v) := by
    have hh := EmbeddedAutomorphismPairsR7.square
      (MatrixPrimeFinitePairsR7.Linear.embedding F L n)
      (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) v
    exact hh.symm
  have ha : Commute (matrixAction L (I:=Fin n) sigma b) F0 := by
    cases b <;> apply MulEquiv.ext <;> intro x <;> apply Units.ext <;> ext i j
    · change sigma (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L (x.val i j))=
        FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L (sigma (x.val i j))
      rw [FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,map_pow]
    · change sigma (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L (x.inv j i))=
        FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L (sigma (x.inv j i))
      rw [FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,map_pow]
  refine ⟨l,v,hv,LeftCentralizerRationalizationR7.corrected_commutes F0 _ _ hfixed ha,?_⟩
  intro x
  rw [hv]
  have he : (MulAut.conj (l.val*SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) x=
      l.val*((MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) x)*l.val⁻¹ := by
    change (l.val*SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b x*(l.val*SpecialLinearGroup.toGL y)⁻¹=
      l.val*(SpecialLinearGroup.toGL y*matrixAction L (I:=Fin n) sigma b x*(SpecialLinearGroup.toGL y)⁻¹)*l.val⁻¹
    group
  rw [he]
  exact ((Subgroup.mem_normalizer_iff.mp ((M).le_normalizer l.property) _).symm).trans
    (ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (scalarFrobenius F L) d n lam a hgraph (Fin n)
      (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h sigma b (SpecialLinearGroup.toGL y) c hy x)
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

theorem rational_action (K : Type) [Field K] [Algebra F K]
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
      FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom v.val=l.val*SpecialLinearGroup.toGL y ∧
      Commute (MulAut.conj (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom v.val)*matrixAction L (I:=Fin n) sigma b) F0 ∧
      ∀x,(MulAut.conj (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom v.val)*matrixAction L (I:=Fin n) sigma b) x∈M ↔ x∈M := by
  obtain ⟨l,v,hv⟩ := SourceAllPairFiniteCorrectionR7.Unitary.finite_left
    F L d n lam h a hgraph K hquad e hEquation hn hEven hOdd sigma b y c hy
  have hfixed : F0 (FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom v.val)=FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom v.val := by
    have hh := EmbeddedAutomorphismPairsR7.square
      (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n)
      (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) v
    exact hh.symm
  have ha : Commute (matrixAction L (I:=Fin n) sigma b) F0 := by
    apply MulEquiv.ext
    intro x
    exact (StandardUnitaryMatrixActionsR7.standardF_action_commute L F n sigma b x).symm
  refine ⟨l,v,hv,LeftCentralizerRationalizationR7.corrected_commutes F0 _ _ hfixed ha,?_⟩
  intro x
  rw [hv]
  have he : (MulAut.conj (l.val*SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) x=
      l.val*((MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) x)*l.val⁻¹ := by
    change (l.val*SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b x*(l.val*SpecialLinearGroup.toGL y)⁻¹=
      l.val*(SpecialLinearGroup.toGL y*matrixAction L (I:=Fin n) sigma b x*(SpecialLinearGroup.toGL y)⁻¹)*l.val⁻¹
    group
  rw [he]
  exact ((Subgroup.mem_normalizer_iff.mp ((M).le_normalizer l.property) _).symm).trans
    (ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (inverseFrobenius F L) d n lam a hgraph (Fin n)
      (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h sigma b (SpecialLinearGroup.toGL y) c hy x)
end Unitary
end Feit.SourceAllPairRationalActionsR7
