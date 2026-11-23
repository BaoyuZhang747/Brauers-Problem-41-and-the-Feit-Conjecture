import Feit.TypeALinearStandardReductionR45
import Feit.TypeALinearNoGraphRawInputR46
import Feit.TypeALinearMixedRawInputR45

/-! Guarded original linear Type-A dispatcher. The retained reduction supplies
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

namespace Feit.TypeALinearGuardedOriginalConclusionR68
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

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.LinearCharacterExhaustionInput h hb hJordan hGL)
  (hres : GreenUnipotentRestrictionInputR3.LinearUnipotentRestrictionInput h hb hJordan)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)

  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (U : NormalizedLinearSourceCharacterInterfaceR6.LinearSourceMap F L p psi
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L))
  (hE2 : NormalizedLinearSourceCharacterInterfaceR6.LinearPublishedEvaluation F L p psi h hb hJordan
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L) U)
  (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan)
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
variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F))
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

variable (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)


variable (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)

/-- Precise source-application obligations for the two original proper-Levi cases. -/
def GuardedProperLeviSource : Prop :=
  letI : Group.IsPerfect (SpecialLinearGroup (Fin n) F) := (hClassical F n hn3).1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n)) :=
    (hClassical F n hn3).2
  (∀ (lam : ActualSourceScalarLabelsR5.LinearScalarLabels F L n)
    (hAbove : Irr.LiesAbove SpecialLinearGroup.toGL chi (U.character n hn lam))
    (hno : StandardLinearStabilizerImageR7.projection F (Fin n)
      (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉
        StandardLinearStabilizerImageR7.image F (Fin n) chi)
    (hNonSingle : ¬ ∃ c : Lˣ,
      c ∈ support (weight L (scalarFrobenius F L) (commonLevel n) n lam) ∧
      ∀ x ∈ support (weight L (scalarFrobenius F L) (commonLevel n) n lam),
        c⁻¹ * x ∈ stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n lam)),
    ∃ (Kmodel : Type) (fieldModel : Field Kmodel),
      letI : Field Kmodel := fieldModel
      ∃ (finiteModel : Fintype Kmodel) (algebraModel : Algebra Kmodel L),
        letI : Fintype Kmodel := finiteModel
        letI : Algebra Kmodel L := algebraModel
        ∃ hDomainH : FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm)) (SourceLeviFrobeniusSchemeR8.Linear.lowerF F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang p f hq (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)),
        ∃ hDomainG : let selectedOriginal := (TypeALinearNoGraphSelectedGeometryR44.chosenData (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V) (U := U) (rho := (U.character n hn lam)) (f := f) (chi := chi) (hE2 := hE2) (hrho := rfl) (hEval := hEval) (hColumn := hColumn) (hNat := hNat) (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift) (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hAbove));
    FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)) (CategoryTheory.End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).b) 1)),
        ∃ geo : TypeALinearNoGraphRawInputR46.Geometry
          (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
  (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
  (U := U) (rho := (U.character n hn lam)) (f := f) (chi := chi)
  (hE2 := hE2) (hrho := rfl) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
  (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois)
  (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
  (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hAbove)
  (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG),
          Nonempty (TypeALinearNoGraphRawInputR46.Input
          (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
  (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
  (U := U) (rho := (U.character n hn lam)) (f := f) (chi := chi)
  (hE2 := hE2) (hrho := rfl) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
  (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois)
  (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
  (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hAbove)
  (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG) (geo := geo))) ∧
  (∀ (lam : ActualSourceScalarLabelsR5.LinearScalarLabels F L n)
    (hAbove : Irr.LiesAbove SpecialLinearGroup.toGL chi (U.character n hn lam))
    (hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n)
      (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈
        StandardLinearStabilizerImageR7.image F (Fin n) chi),
    let scalarData := TypeALinearOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGL hsep F L p psi U hE2 n hn lam
        (U.character n hn lam) rfl chi hAbove hKL hn3 f hq hgraphE
    ∀ (u : Lˣ)
      (hu : weight L (scalarFrobenius F L) (commonLevel n) n lam u ≠ 0)
      (hmoved : u⁻¹ * ((Classical.choose scalarData).val * u⁻¹) ∉
        stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n lam)),
    ∃ geo : TypeALinearMixedRawInputR45.Geometry
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
  («hCycles» := hCycles) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2)
  («rho» := (U.character n hn lam)) («hrho» := rfl) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hAbove)
  (hGL := hGL) (hsep := hsep),
      Nonempty (TypeALinearMixedRawInputR45.Input
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
  («hCycles» := hCycles) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2)
  («rho» := (U.character n hn lam)) («hrho» := rfl) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hAbove)
  (hGL := hGL) (hsep := hsep) (geo := geo)))

include hLang ht hs hdual homega hmon hE2 hEval hColumn hNat hCycles hclosed hp hchar hSigned hGalois hCovariance
  hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq
  hGL hGLunip hKostka hsep hEx hres hpieri hClassical input hHC in
/-- Original chi has the full-stabilizer matched conclusion after supplying exact raw source applications. -/
theorem original_conclusion
    (hSource : GuardedProperLeviSource
    (h := h) (hb := hb) (hJordan := hJordan) (hGL := hGL) (hsep := hsep)
    (p := p) (n := n) (hn := hn) (hLang := hLang) (hCycles := hCycles)
    (psi := psi) (V := V) (U := U) (hE2 := hE2) (hEval := hEval)
    (hColumn := hColumn) (hNat := hNat) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance)
    (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
    (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (f := f) (hq := hq)
    (chi := chi) (hClassical := hClassical) (F := F) (L := L) (hGeneralLang := hGeneralLang))
    (hBrauer : ∀ (G0 : Type) [Group G0] [Finite G0], BrauerRealisationInput G0) :
    Nonempty (CyclotomicMatchedPairRealization (SpecialLinearGroup (Fin n) F)
      chi.realization (automorphisms chi)) := by
  classical
  letI : Group.IsPerfect (SpecialLinearGroup (Fin n) F) := (hClassical F n hn3).1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n)) :=
    (hClassical F n hn3).2
  obtain ⟨hNoGraph, hMixed⟩ := hSource
  obtain ⟨lam, hAbove, hResult⟩ := TypeALinearStandardReductionR45.original_standard_reduction
    (h := h) (hb := hb) (ht := ht) (hs := hs) (hdual := hdual)
    (homega := homega) (hmon := hmon) (hJordan := hJordan) (hGL := hGL) (hGLunip := hGLunip)
    (hKostka := hKostka) (hsep := hsep) (hEx := hEx) (hres := hres) (hpieri := hpieri)
    (p := p) (n := n) (hn := hn) (hLang := hLang) (hCycles := hCycles)
    (psi := psi) (V := V) (U := U) (hE2 := hE2) (hEval := hEval)
    (hColumn := hColumn) (hNat := hNat) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance)
    (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
    (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (f := f) (hq := hq)
    (chi := chi) (hClassical := hClassical) (input := input) (hHC := hHC) (F := F)
    (L := L) hBrauer
  rcases hResult with hDone | ⟨_hstairs, hnot, hCase⟩
  · exact hDone
  rcases hCase with hno | ⟨hgraphE, u, hu, hmoved⟩
  · obtain ⟨Kmodel, fieldModel, finiteModel, algebraModel, hDomainH, hDomainG, geo, ⟨Dinput⟩⟩ :=
      hNoGraph lam hAbove hno hnot
    letI : Field Kmodel := fieldModel
    letI : Fintype Kmodel := finiteModel
    letI : Algebra Kmodel L := algebraModel
    obtain ⟨P, _hfield, _hlower⟩ := TypeALinearNoGraphRawInputR46.original_matched_of_input
      (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
      (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
      (U := U) (rho := (U.character n hn lam)) (f := f) (chi := chi)
      (hE2 := hE2) (hrho := rfl) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
      (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois)
      (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
      (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
      (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hAbove)
      (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG) (geo := geo) Dinput hnot hBrauer
    exact ⟨P⟩
  · obtain ⟨geo, ⟨Dinput⟩⟩ := hMixed lam hAbove hgraphE u hu hmoved
    obtain ⟨P, _hfield, _hlower⟩ := TypeALinearMixedRawInputR45.original_matched_of_input
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
      («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
      («hCycles» := hCycles) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2)
      («rho» := (U.character n hn lam)) («hrho» := rfl) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
      («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
      («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
      («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
      («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hAbove)
      (hGL := hGL) (hsep := hsep) (geo := geo) Dinput u hu hmoved hBrauer
    exact ⟨P⟩

end Feit.TypeALinearGuardedOriginalConclusionR68
