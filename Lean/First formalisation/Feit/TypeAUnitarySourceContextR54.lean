import Feit.TypeAUnitarySourceAssemblyR54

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
namespace Feit.TypeAUnitarySourceContextR54

open TypeAUnitaryOriginalConclusionR46
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct
open CenteredStandardSpecialUnitaryR3
open NormalizedUnitarySourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourcePacketTwoColourR6 OrdinaryUnequalSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceUnitaryMatchedCasesR6


open NormalizedUnitarySourceCharacterInterfaceR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ActualScalarFamilyCharactersR6 CenteredUnipotentCharacterValuesR2

open NormalizedUnitarySourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceUnitaryMatchedCasesR6

open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryDeterminantR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitarySourceCoordinatesR6 MarkedUnitarySourceLeviR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
open NormalizedUnitarySourceCharacterInterfaceR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p n : ℕ) [hp : Fact p.Prime] [hchar : CharP L p] [Algebra (ZMod p) F]
  (K : Type) [Field K] [Algebra F K] [Algebra (ZMod p) K]
  (hquad : Module.finrank F K = 2) (iK : K →ₐ[F] L)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
local instance finiteSU (n : ℕ) : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteGU (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteLevi (a b : ℕ) : Finite (MarkedUnitaryLeviFactorsR6.unitaryLevi F K hquad a b) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance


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
  hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan
  hGUunip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan
  hKostka : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan
  hsep : UnitaryFormulaInjectivityInput h hb hJordan
  hEx : FullGreenFormulaClassificationInputR5.UnitaryCharacterExhaustionInput h hb hJordan hGU
  hres : GreenUnipotentRestrictionInputR3.UnitaryUnipotentRestrictionInput h hb hJordan
  hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput
  hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput
  hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan
  hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan
  hn : 0<n
  hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L
  hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L
  hOddCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.UnitaryStatement (FiniteFrobeniusFixedFieldR6.field F L r) L
  psi : SourceFiniteFieldConventionR5.Convention L p
  V : PublishedSource F L p psi
  hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad
  U : NormalizedUnitarySourceCharacterInterfaceR6.UnitarySourceMap F K L hquad iK p psi
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove)
  hE2 : NormalizedUnitarySourceCharacterInterfaceR6.UnitaryPublishedEvaluation F K L hquad iK p psi h hb hJordan
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove) U
  hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V
  hColumn : ActualProfileToralColumnInterfaceR8.UnitaryColumnInput F L p psi V h hb hJordan K hquad iK hGrove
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
  hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput
  hn3 : 3≤n
  f : ℕ
  hq : Nat.card F=p^f
  hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput
  input : ComplementConjugacyInputR3.PublishedInput
  hq3 : n=3 → 2<Nat.card F
  hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad iK p psi h hb ht hJordan hGL hGU
  hMixed : UnitaryMixedHCOperatorStatementR6.MixedInductionStatement F K L hquad iK p psi h hb ht hJordan hGL hGU
  hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement
  hSource : forall chi : Irr (standardSU F K hquad n), ProperLeviSource
    (h := h) (hb := hb) (hJordan := hJordan) (hGU := hGU) (hsep := hsep)
    (p := p) (n := n) (hn := hn) (hLang := hLang) (hCycles := hCycles) (hOddCycles := hOddCycles) (hGrove := hGrove) (K := K) (hquad := hquad) (iK := iK)
    (psi := psi) (V := V) (U := U) (hE2 := hE2) (hEval := hEval)
    (hColumn := hColumn) (hNat := hNat) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance)
    (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
    (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (f := f) (hq := hq)
    (chi := chi) (hClassical := hClassical) (hq3 := hq3) (F := F) (L := L) (hGeneralLang := hGeneralLang)
  hBrauer : forall (G0 : Type) [Group G0] [Finite G0], BrauerRealisationInput G0

include hclosed hp hchar in
/-- Direct use of the already checked family application on its same carrier. -/
theorem source_condition (D : Context (F := F) (L := L) (p := p) (n := n) (K := K) (hquad := hquad) (iK := iK)) :
    CyclotomicSourceCondition (standardSU F K hquad n) := by
  exact TypeAUnitarySourceAssemblyR54.original_source_condition
    (h := D.h) (hb := D.hb) (ht := D.ht) (hs := D.hs) (hdual := D.hdual)
    (homega := D.homega) (hmon := D.hmon) (hJordan := D.hJordan) (hGU := D.hGU) (hGUunip := D.hGUunip)
    (hKostka := D.hKostka) (hsep := D.hsep) (hEx := D.hEx) (hres := D.hres) (hpieri := D.hpieri)
    (hmn := D.hmn) (hGL := D.hGL) (hsepGL := D.hsepGL) (p := p) (n := n)
    (hn := D.hn) (hLang := D.hLang) (hCycles := D.hCycles) (hOddCycles := D.hOddCycles) (K := K)
    (hquad := hquad) (iK := iK) (psi := D.psi) (V := D.V) (hGrove := D.hGrove)
    (U := D.U) (hE2 := D.hE2) (hEval := D.hEval) (hColumn := D.hColumn) (hNat := D.hNat)
    (hSigned := D.hSigned) (hGalois := D.hGalois) (hCovariance := D.hCovariance) (hPartition := D.hPartition) (hConjugacy := D.hConjugacy)
    (hEquivariance := D.hEquivariance) (hNormalizer := D.hNormalizer) (hLift := D.hLift) (hAmbient := D.hAmbient) (hKL := D.hKL)
    (hn3 := D.hn3) (f := D.f) (hq := D.hq) (hClassical := D.hClassical)
    (input := D.input) (hq3 := D.hq3) (hPure := D.hPure) (hMixed := D.hMixed) (F := F)
    (L := L) (hGeneralLang := D.hGeneralLang) (hSource := D.hSource) (hBrauer := D.hBrauer)

include hclosed hp hchar in
/-- Attach precisely the supplied universal cover of the original simple group. -/
theorem has_source (D : Context (F := F) (L := L) (p := p) (n := n) (K := K) (hquad := hquad) (iK := iK))
    (S : NonabelianFiniteSimpleGroup)
    (cover : UniversalPerfectCentralCover (standardSU F K hquad n) S.Carrier) :
    HasCyclotomicSource S := by
  refine ⟨{ Carrier := standardSU F K hquad n, cover := cover }, ?_⟩
  exact source_condition F L p n K hquad iK D

end Feit.TypeAUnitarySourceContextR54
