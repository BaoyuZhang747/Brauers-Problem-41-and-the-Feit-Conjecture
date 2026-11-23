import Feit.SourceOriginalTypeACaseConclusionsR8
import Feit.SourceOriginalLeviGeometryR8

/-! Strengthen the actual all-character case theorem with the constructed
original F-Levi geometry for its SAME single label. `Retaining` transparently
keeps the literal complete old existential payload, including its original
covering character, full algebraic dual-centralizer containment and all
branch-specific Brauer quantifiers. No caller-supplied case predicate,
case conclusion or geometric witness occurs in either final theorem.
This does not close the remaining matched-skew/geometric-induction join. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceOriginalLeviCaseConclusionsR8
/-- The proof argument fixes the exact existing existential payload. -/
def Retaining {A : Sort u} {P : A→Prop} (_result : ∃a,P a) (Q : A→Prop) : Prop :=
  ∃a,P a ∧ Q a

theorem retaining {A : Sort u} {P : A→Prop} (result : ∃a,P a) (Q : A→Prop)
    (hQ : ∀a,Q a) : Retaining result Q := by
  obtain ⟨a,ha⟩ := result
  exact ⟨a,ha,hQ a⟩
end Feit.SourceOriginalLeviCaseConclusionsR8

namespace Feit.SourceOriginalLeviCaseConclusionsR8.Linear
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
variable (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L (Fin n))

include hDescent in
theorem all_constituents_with_original_levi :
    Retaining (SourceOriginalTypeACaseConclusionsR8.Linear.all_constituents
      (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGL:=hGL) (hGLunip:=hGLunip) (hKostka:=hKostka) (hsep:=hsep) (hEx:=hEx) (hres:=hres) (hpieri:=hpieri) (F:=F) (L:=L) (p:=p) (n:=n) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (hClassical:=hClassical) (input:=input) (hSL:=hSL) (hHC:=hHC))
      (fun lam => SourceOriginalLeviGeometryR8.Linear.LabelGeometry F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) := by
  apply retaining
  intro lam
  exact SourceOriginalLeviGeometryR8.Linear.label_geometry F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang hDescent

end Feit.SourceOriginalLeviCaseConclusionsR8.Linear

namespace Feit.SourceOriginalLeviCaseConclusionsR8.Unitary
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
variable (hDescent :
  letI : Algebra K L := iK.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom iK
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

include hDescent in
theorem all_constituents_with_original_levi :
    Retaining (SourceOriginalTypeACaseConclusionsR8.Unitary.all_constituents
      (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGU:=hGU) (hGUunip:=hGUunip) (hKostka:=hKostka) (hsep:=hsep) (hEx:=hEx) (hres:=hres) (hpieri:=hpieri) (hmn:=hmn) (hGL:=hGL) (hsepGL:=hsepGL) (F:=F) (L:=L) (p:=p) (n:=n) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (hClassical:=hClassical) (input:=input) (hOddCycles:=hOddCycles) (K:=K) (hquad:=hquad) (iK:=iK) (hGrove:=hGrove) (hSU:=hSU) (hq3:=hq3) (hPure:=hPure) (hMixed:=hMixed))
      (fun lam => SourceOriginalLeviGeometryR8.Unitary.LabelGeometry F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK) := by
  apply retaining
  intro lam
  exact SourceOriginalLeviGeometryR8.Unitary.label_geometry F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK hDescent hn3

end Feit.SourceOriginalLeviCaseConclusionsR8.Unitary

