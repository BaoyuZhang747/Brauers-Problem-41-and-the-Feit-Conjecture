import Feit.TypeALinearSourceAssemblyR54

/-! Source-faithful packaging of the already compiled Type-A application.
All fields below are copied from its antecedent telescope. In particular,
`hSource` is still the original proper-Levi interpretation/application
obligation for every character, not a published theorem or a source-result
field. The actual universal-cover map is supplied to the final wrapper.
No new mathematical argument is introduced by this package. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxErrors 10
namespace Feit.TypeALinearSourceContextR54

open TypeALinearOriginalConclusionR46
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct

open NormalizedLinearSourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourcePacketTwoColourR6 OrdinaryUnequalSelectorCoordinatesR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceLinearMatchedCasesR6


open NormalizedLinearSourceCharacterInterfaceR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open ActualScalarFamilyCharactersR6 CenteredUnipotentCharacterValuesR2

open NormalizedLinearSourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformSelectorCoordinatesR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceLinearMatchedCasesR6

open MarkedLinearNonstaircaseConclusionR6 MarkedLinearSourceLeviR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearInflationPacketsR6 MarkedLinearSourceCoordinatesR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
open NormalizedLinearSourceCharacterInterfaceR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p n : ℕ) [hp : Fact p.Prime] [hchar : CharP L p] [Algebra (ZMod p) F]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _

/-- Explicit antecedent data; no matched pair or source condition field. -/
structure Context where
  h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput
  hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h
  ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h
  hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h
  hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput
  homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht
  hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput
  hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0}
  hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan
  hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan
  hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan
  hsep : LinearFormulaInjectivityInput h hb hJordan
  hEx : FullGreenFormulaClassificationInputR5.LinearCharacterExhaustionInput h hb hJordan hGL
  hres : GreenUnipotentRestrictionInputR3.LinearUnipotentRestrictionInput h hb hJordan
  hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput
  hn : 0<n
  hLang : FiniteClassicalLangStatementR6.LinearStatement F L
  hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L
  psi : SourceFiniteFieldConventionR5.Convention L p
  V : PublishedSource F L p psi
  U : NormalizedLinearSourceCharacterInterfaceR6.LinearSourceMap F L p psi
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L)
  hE2 : NormalizedLinearSourceCharacterInterfaceR6.LinearPublishedEvaluation F L p psi h hb hJordan
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L) U
  hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V
  hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan
  hNat : ClassicalConcreteToralNaturalityR8.ToralColumnNaturalityInput F L p psi V
  hSigned : SignedSeriesBijectionInput p psi V
  hGalois : DLGaloisCommutationInput p psi V
  hCovariance : DLAutomorphismCommutationInput F L p psi V
  hPartition : RationalSeriesPartitionInput p psi V
  hConjugacy : RationalSeriesConjugacyInput F L p psi V
  hEquivariance : SeriesEquivarianceInput p psi V
  hNormalizer : OrdinarySeriesNormalizerInput p psi V
  hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L)
  hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi V
  hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput
  hn3 : 3≤n
  f : ℕ
  hq : Nat.card F=p^f
  hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput
  input : ComplementConjugacyInputR3.PublishedInput
  hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb
  hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement
  hSource : forall chi : Irr (SpecialLinearGroup (Fin n) F), ProperLeviSource
    (h := h) (hb := hb) (hJordan := hJordan) (hGL := hGL) (hsep := hsep)
    (p := p) (n := n) (hn := hn) (hLang := hLang) (hCycles := hCycles)
    (psi := psi) (V := V) (U := U) (hE2 := hE2) (hEval := hEval)
    (hColumn := hColumn) (hNat := hNat) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance)
    (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
    (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (f := f) (hq := hq)
    (chi := chi) (hClassical := hClassical) (F := F) (L := L) (hGeneralLang := hGeneralLang)
  hBrauer : forall (G0 : Type) [Group G0] [Finite G0], BrauerRealisationInput G0

include hclosed hp hchar in
/-- Direct use of the already checked family application on its same carrier. -/
theorem source_condition (D : Context (F := F) (L := L) (p := p) (n := n)) :
    CyclotomicSourceCondition (SpecialLinearGroup (Fin n) F) := by
  exact TypeALinearSourceAssemblyR54.original_source_condition
    (h := D.h) (hb := D.hb) (ht := D.ht) (hs := D.hs) (hdual := D.hdual)
    (homega := D.homega) (hmon := D.hmon) (hJordan := D.hJordan) (hGL := D.hGL) (hGLunip := D.hGLunip)
    (hKostka := D.hKostka) (hsep := D.hsep) (hEx := D.hEx) (hres := D.hres) (hpieri := D.hpieri)
    (p := p) (n := n) (hn := D.hn) (hLang := D.hLang) (hCycles := D.hCycles)
    (psi := D.psi) (V := D.V) (U := D.U) (hE2 := D.hE2) (hEval := D.hEval)
    (hColumn := D.hColumn) (hNat := D.hNat) (hSigned := D.hSigned) (hGalois := D.hGalois) (hCovariance := D.hCovariance)
    (hPartition := D.hPartition) (hConjugacy := D.hConjugacy) (hEquivariance := D.hEquivariance) (hNormalizer := D.hNormalizer) (hLift := D.hLift)
    (hAmbient := D.hAmbient) (hKL := D.hKL) (hn3 := D.hn3) (f := D.f) (hq := D.hq)
    (hClassical := D.hClassical) (input := D.input) (hHC := D.hHC) (F := F)
    (L := L) (hGeneralLang := D.hGeneralLang) (hSource := D.hSource) (hBrauer := D.hBrauer)

include hclosed hp hchar in
/-- Attach precisely the supplied universal cover of the original simple group. -/
theorem has_source (D : Context (F := F) (L := L) (p := p) (n := n))
    (S : NonabelianFiniteSimpleGroup)
    (cover : UniversalPerfectCentralCover (SpecialLinearGroup (Fin n) F) S.Carrier) :
    HasCyclotomicSource S := by
  refine ⟨{ Carrier := SpecialLinearGroup (Fin n) F, cover := cover }, ?_⟩
  exact source_condition F L p n D

end Feit.TypeALinearSourceContextR54
