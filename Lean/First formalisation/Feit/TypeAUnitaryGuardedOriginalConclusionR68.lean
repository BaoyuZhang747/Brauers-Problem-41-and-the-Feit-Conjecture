import Feit.TypeAUnitaryStandardReductionR45
import Feit.TypeAUnitaryNoGraphRawInputR46
import Feit.TypeAUnitaryMixedRawInputR46

/-! Guarded original unitary Type-A dispatcher. The retained reduction supplies
hNonSingle in the no-graph branch and the SAME selected scalar's moved witnesses
in the graph branch. Only those actual guarded Geometry/Input providers are
requested here; their construction from the original geometry and precise cited
inputs remains a separate obligation. No matched conclusion is a provider field,
and this module alone does not certify the complete Type-A manuscript family. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxErrors 10

namespace Feit.TypeAUnitaryGuardedOriginalConclusionR68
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

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hGUunip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.UnitaryCharacterExhaustionInput h hb hJordan hGU)
  (hres : GreenUnipotentRestrictionInputR3.UnitaryUnipotentRestrictionInput h hb hJordan)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)
  (hOddCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.UnitaryStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (U : NormalizedUnitarySourceCharacterInterfaceR6.UnitarySourceMap F K L hquad iK p psi
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove))
  (hE2 : NormalizedUnitarySourceCharacterInterfaceR6.UnitaryPublishedEvaluation F K L hquad iK p psi h hb hJordan
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove) U)
  (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.UnitaryColumnInput F L p psi V h hb hJordan K hquad iK hGrove)
  (hNat : ClassicalConcreteToralNaturalityR8.ToralColumnNaturalityInput F L p psi V)
  (hSigned : SignedSeriesBijectionInput p psi V)
  (hGalois : DLGaloisCommutationInput p psi V)
  (hCovariance : DLAutomorphismCommutationInput F L p psi V)
  (hPartition : RationalSeriesPartitionInput p psi V)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
  (hEquivariance : SeriesEquivarianceInput p psi V)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi V)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi V)
variable [Algebra (ZMod p) F] [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
local instance finiteSU (n : ℕ) : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteGU (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteLevi (a b : ℕ) : Finite (MarkedUnitaryLeviFactorsR6.unitaryLevi F K hquad a b) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad n))
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

variable (hq3 : n=3 → 2<Nat.card F)
  (hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad iK p psi h hb ht hJordan hGL hGU)
  (hMixed : UnitaryMixedHCOperatorStatementR6.MixedInductionStatement F K L hquad iK p psi h hb ht hJordan hGL hGU)
variable (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)

/-- Precise source-application obligations for the two original proper-Levi cases. -/
def GuardedProperLeviSource : Prop :=
  letI : Group.IsPerfect (standardSU F K hquad n) := (hClassical F K hquad n hn3 hq3).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n) :=
    (hClassical F K hquad n hn3 hq3).2
  (∀ (lam : ActualSourceScalarLabelsR5.UnitaryScalarLabels F L n)
    (hAbove : Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn lam))
    (hno : SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∉
        StandardUnitaryStabilizerImageR7.image F K hquad n chi)
    (hNonSingle : ¬ ∃ c : Lˣ,
      c ∈ support (weight L (inverseFrobenius F L) (commonLevel n) n lam) ∧
      ∀ x ∈ support (weight L (inverseFrobenius F L) (commonLevel n) n lam),
        c⁻¹ * x ∈ stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n lam)),
    ∃ (Kmodel : Type) (fieldModel : Field Kmodel),
      letI : Field Kmodel := fieldModel
      ∃ (finiteModel : Fintype Kmodel) (algebraModel : Algebra Kmodel L),
        letI : Fintype Kmodel := finiteModel
        letI : Algebra Kmodel L := algebraModel
        ∃ hDomainH : FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm)) (SourceLeviFrobeniusSchemeR8.Unitary.lowerF F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang p f hq (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)),
        ∃ hDomainG : FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)) (CategoryTheory.End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) (true) 1)),
        ∃ geo : TypeAUnitaryNoGraphRawInputR46.Geometry
          (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
  (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
  (U := U) (rho := (U.character n hn lam)) (f := f) (chi := chi)
  (hE2 := hE2) (hrho := rfl) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
  (hCycles := hCycles) (hOddCycles := hOddCycles) (hGrove := hGrove) (K := K) (hquad := hquad) (iK := iK) (hSigned := hSigned) (hGalois := hGalois)
  (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
  (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hAbove)
  (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG),
          Nonempty (TypeAUnitaryNoGraphRawInputR46.Input
          (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
  (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
  (U := U) (rho := (U.character n hn lam)) (f := f) (chi := chi)
  (hE2 := hE2) (hrho := rfl) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
  (hCycles := hCycles) (hOddCycles := hOddCycles) (hGrove := hGrove) (K := K) (hquad := hquad) (iK := iK) (hSigned := hSigned) (hGalois := hGalois)
  (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
  (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hAbove)
  (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG) (geo := geo))) ∧
  (∀ (lam : ActualSourceScalarLabelsR5.UnitaryScalarLabels F L n)
    (hAbove : Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn lam))
    (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈
        StandardUnitaryStabilizerImageR7.image F K hquad n chi),
    let scalarData := TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam
        (U.character n hn lam) rfl chi hAbove hKL hn3 f hq hgraphE
    ∀ (u : Lˣ)
      (hu : weight L (inverseFrobenius F L) (commonLevel n) n lam u ≠ 0)
      (hmoved : u⁻¹ * ((Classical.choose scalarData).val * u⁻¹) ∉
        stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n lam)),
    ∃ geo : TypeAUnitaryMixedRawInputR46.Geometry
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2)
  («rho» := (U.character n hn lam)) («hrho» := rfl) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hAbove)
  (hGU := hGU) (hsep := hsep),
      Nonempty (TypeAUnitaryMixedRawInputR46.Input
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2)
  («rho» := (U.character n hn lam)) («hrho» := rfl) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hAbove)
  (hGU := hGU) (hsep := hsep) (geo := geo)))

include hLang ht hs hdual homega hmon hE2 hEval hColumn hNat hCycles hOddCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq hGU hGUunip hKostka hsep hEx hres hpieri hClassical input hGL hsepGL hmn hq3 hPure hMixed in
/-- Original chi has the full-stabilizer matched conclusion after supplying exact raw source applications. -/
theorem original_conclusion
    (hSource : GuardedProperLeviSource
    (h := h) (hb := hb) (hJordan := hJordan) (hGU := hGU) (hsep := hsep)
    (p := p) (n := n) (hn := hn) (hLang := hLang) (hCycles := hCycles) (hOddCycles := hOddCycles) (hGrove := hGrove) (K := K) (hquad := hquad) (iK := iK)
    (psi := psi) (V := V) (U := U) (hE2 := hE2) (hEval := hEval)
    (hColumn := hColumn) (hNat := hNat) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance)
    (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
    (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (f := f) (hq := hq)
    (chi := chi) (hClassical := hClassical) (hq3 := hq3) (F := F) (L := L) (hGeneralLang := hGeneralLang))
    (hBrauer : ∀ (G0 : Type) [Group G0] [Finite G0], BrauerRealisationInput G0) :
    Nonempty (CyclotomicMatchedPairRealization (standardSU F K hquad n)
      chi.realization (automorphisms chi)) := by
  classical
  letI : Group.IsPerfect (standardSU F K hquad n) := (hClassical F K hquad n hn3 hq3).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n) :=
    (hClassical F K hquad n hn3 hq3).2
  obtain ⟨hNoGraph, hMixedGeometry⟩ := hSource
  obtain ⟨lam, hAbove, hResult⟩ := TypeAUnitaryStandardReductionR45.original_standard_reduction
    (h := h) (hb := hb) (ht := ht) (hs := hs) (hdual := hdual)
    (homega := homega) (hmon := hmon) (hJordan := hJordan) (hGU := hGU) (hGUunip := hGUunip)
    (hKostka := hKostka) (hsep := hsep) (hEx := hEx) (hres := hres) (hpieri := hpieri)
    (hmn := hmn) (hGL := hGL) (hsepGL := hsepGL) (p := p) (n := n)
    (hn := hn) (hLang := hLang) (hCycles := hCycles) (hOddCycles := hOddCycles) (K := K)
    (hquad := hquad) (iK := iK) (psi := psi) (V := V) (hGrove := hGrove)
    (U := U) (hE2 := hE2) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
    (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
    (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift) (hAmbient := hAmbient) (hKL := hKL)
    (hn3 := hn3) (f := f) (hq := hq) (chi := chi) (hClassical := hClassical)
    (input := input) (hq3 := hq3) (hPure := hPure) (hMixed := hMixed) (F := F)
    (L := L) hBrauer
  rcases hResult with hDone | ⟨_hstairs, hnot, hCase⟩
  · exact hDone
  rcases hCase with hno | ⟨hgraphE, u, hu, hmoved⟩
  · obtain ⟨Kmodel, fieldModel, finiteModel, algebraModel, hDomainH, hDomainG, geo, ⟨Dinput⟩⟩ :=
      hNoGraph lam hAbove hno hnot
    letI : Field Kmodel := fieldModel
    letI : Fintype Kmodel := finiteModel
    letI : Algebra Kmodel L := algebraModel
    obtain ⟨P, _hfield, _hlower⟩ := TypeAUnitaryNoGraphRawInputR46.original_matched_of_input
      (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
      (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
      (U := U) (rho := (U.character n hn lam)) (f := f) (chi := chi)
      (hE2 := hE2) (hrho := rfl) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
      (hCycles := hCycles) (hOddCycles := hOddCycles) (hGrove := hGrove) (K := K) (hquad := hquad) (iK := iK) (hSigned := hSigned) (hGalois := hGalois)
      (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
      (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
      (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hAbove)
      (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG) (geo := geo) Dinput hnot hBrauer
    exact ⟨P⟩
  · obtain ⟨geo, ⟨Dinput⟩⟩ := hMixedGeometry lam hAbove hgraphE u hu hmoved
    obtain ⟨P, _hfield, _hlower⟩ := TypeAUnitaryMixedRawInputR46.original_matched_of_input
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
      («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
      («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2)
      («rho» := (U.character n hn lam)) («hrho» := rfl) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
      («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
      («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
      («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
      («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hAbove)
      (hGU := hGU) (hsep := hsep) (geo := geo) Dinput u hu hmoved hBrauer
    exact ⟨P⟩

end Feit.TypeAUnitaryGuardedOriginalConclusionR68
