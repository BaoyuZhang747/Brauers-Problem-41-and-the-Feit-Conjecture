import Feit.TypeAMixedTraceReuseR46
import Feit.TypeAUnitaryMixedMatchedR44
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 10
/-! Exact raw geometric input package for the SAME selected mixed witness.
The package contains no character, extension, full action or matched output.
Its concrete source applicability remains explicit; this file only consumes
these raw data through the original matched constructor. -/
namespace Feit.TypeAUnitaryMixedRawInputR46
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7 MatrixPermutationConjugationR3
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open ClassicalCompactSupportInterfaceR8 VirtualFiberProduct FiniteBimoduleContractionR8
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.overFiniteLimits
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.groupFiniteLimits

open CenteredStandardSpecialUnitaryR3
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top («K» :=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)
  (hOddCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top («K» :=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.UnitaryStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (U : NormalizedUnitarySourceCharacterInterfaceR6.UnitarySourceMap F K L hquad iK p psi
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove))
  (hE2 : NormalizedUnitarySourceCharacterInterfaceR6.UnitaryPublishedEvaluation F K L hquad iK p psi h hb hJordan
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove) U)
  (rho : Irr (CenteredStandardUnitaryGroupR3.standardGU F K hquad n)) (hrho : rho=U.character n hn lam)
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
  (hLift : PrimalRelativeNormalizerLiftInput («F» :=F) («L» :=L))
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi V)
variable [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)

local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
variable (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
local notation "graphData" => TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer
  h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 f hq hgraphE
local notation "z" => Classical.choose graphData
local notation "hgraph" => Classical.choose_spec graphData
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z).val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam (z).val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceUnitarySimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
local notation "eN" => standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK
local notation "M" => rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W
local notation "incl" => lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK



local notation "d" => FiniteTorusDualLabelsR3.commonLevel n
local notation "k" => f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "MM" => M
local notation "sel" => TypeAUnitaryMixedSelectedGeometryR44.chosenData
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
  («z» := z) («hgraph» := hgraph) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
  («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
  («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi)
local notation "c1" => (sel).c1
local notation "hc1" => (sel).hc1
local notation "c2" => (sel).c2
local notation "hc2" => (sel).hc2
local notation "beta" => (sel).beta
local notation "gen" => TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator
  («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := z) («hgraph» := hgraph)
  («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq)
  («chi» := chi) («hgraphE» := hgraphE) («sel» := sel)
local notation "a" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad iK f : Ext)
local notation "t" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad iK f : Ext)
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad iK W p a t
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad iK W p chi a t

local notation "Q" => (SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad iK f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))
local notation "J1" => SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad iK f z hgraph k c1 hc1 c2 hc2 chi

local notation "r" => Nat.card Q
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad iK f W c2 hc2
local notation "Kact" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad iK f W c2 hc2 hq
local notation "Uact" => SourceUnitaryB00StrictSchemeR8.strictAction F L p d n lam hn hLang K hquad iK f hq z hgraph c2 hc2
local notation "ui" => SourceUnitaryB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p iK
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1


local notation "H" => (J1).subgroupOf BB

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad iK n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («K» :=K) («hquad» :=hquad) («e» :=iK) («f» :=f) («hq» :=hq)


local notation "UH" => SourceMixedQuotientSchemeR8.Unitary.strictAction («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («K» :=K) («hquad» :=hquad) («e» :=iK) («f» :=f) («hq» :=hq)



local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "NN" => (sp).range
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.specialNormal

local notation "eta" => SourceMixedFiberCoordinatesR8.Unitary.embedding («F» :=F) («L» :=L) («p» :=p) («n» :=n) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK)
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "hC" => SourceMixedFiberCoordinatesR8.Unitary.centralizer_le_B («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («K» :=K) («hquad» :=hquad) («e» :=iK) («hKL» :=hKL) («hn3» :=hn3)


local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)


open ClassicalCompactSupportInterfaceR8
open VirtualFiberProduct FiniteBimoduleContractionR8
local notation "lower" => SourceMixedFixedCompactSupportR8.Unitary.lowerEquiv («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («K» :=K) («hquad» :=hquad) («e» :=iK) («f» :=f) («hq» :=hq)

local notation "lower0" => SkewLeviOriginalContractionTransportR9.lowerEquiv NN BB lower
local notation "AA0" => SkewLeviFiberCoverRestrictionR9.cover NN BB
local notation "NN0" => SkewLeviFiberCoverRestrictionR9.normal NN BB
local notation "BB0" => SkewLeviFiberCoverRestrictionR9.lower NN BB
local notation "eCoverN" => SkewLeviFiberCoverRestrictionR9.normalEquiv NN BB
local notation "eCoverM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv NN BB
local notation "hCC0" => SkewLeviFiberCoverRestrictionR9.centralizer_le_lower NN BB hC
local notation "chiCover" => VirtualFiberProduct.pullbackIrr eCoverN (VirtualFiberProduct.pullbackIrr (ee).symm chi)



local instance smallerNormal : (H).Normal :=
  SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
local notation "x" => (gen).x
local notation "b" => (gen).b
local notation "m" => r - 1
local notation "hw" => (gen).word
local notation "ho" => (gen).order
local notation "hgen" => (gen).generates
local notation "hpower" => (gen).power
local notation "Yfix" => unitEmbedding iK.toRingHom (x).val.left.val

/-- Actual quotient models and one cohomology realization, prior to the BDR/DL comparisons. -/
structure Geometry where
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L
  Qc : let originalGraph := (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 f hq hgraphE);
      let selectedOriginal := (TypeAUnitaryMixedSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi));
      let selectedGenerator := (TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («sel» := selectedOriginal));
      AlgebraicHomogeneousQuotientStatementR8.QuotientData L
    (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
    (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedGenerator).b) 1 ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
    (ConstantSkewSpecialLinearLangR8.constantInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) (f / (Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))) ((selectedGenerator).b) 1 (unitEmbedding iK.toRingHom (((selectedGenerator).x)).val.left.val) (SourceUnitaryLangDescentR6.solution F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
  Tc : let originalGraph := (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 f hq hgraphE);
      let selectedOriginal := (TypeAUnitaryMixedSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi));
      let selectedGenerator := (TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («sel» := selectedOriginal));
      letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) selectedOriginal.c1 selectedOriginal.hc1 selectedOriginal.c2 selectedOriginal.hc2 chi;
      AlgebraicHomogeneousQuotientStatementR8.QuotientData L
    (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
    (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedGenerator).b) 1 ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
    (ConstantSkewSpecialLinearLangR8.imageInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) (f / (Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))) ((selectedGenerator).b) 1 (unitEmbedding iK.toRingHom (((selectedGenerator).x)).val.left.val) (SourceUnitaryLangDescentR6.solution F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1)
      ((SourceMixedQuotientSchemeR8.Unitary.action («F» :=F) («L» :=L) («p» :=p) («d» :=(FiniteTorusDualLabelsR3.commonLevel n)) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=(Classical.choose originalGraph)) («hgraph» :=(Classical.choose_spec originalGraph)) («chi» :=chi) («k» :=(f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))) («c1» :=((selectedOriginal).c1)) («hc1» :=((selectedOriginal).hc1)) («c2» :=((selectedOriginal).c2)) («hc2» :=((selectedOriginal).hc2)) («K» :=K) («hquad» :=hquad) («e» :=iK) («f» :=f) («hq» :=hq)) (CyclicQuotientActionExtension.powerElement (((SourceUnitaryMixedRegularFieldImageR8.B1 F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi)).subgroupOf (SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) hLang K hquad iK f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 ((selectedOriginal).c2) ((selectedOriginal).hc2) hLang K hquad iK f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) ((selectedGenerator).x))))
  hReduced : let originalGraph := (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 f hq hgraphE);
      let selectedOriginal := (TypeAUnitaryMixedSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi));
      let selectedGenerator := (TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («sel» := selectedOriginal));
      IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1)).X.left
  hOrbit : ReducedOrbitImmersionInputR8.Statement L
  C : PublishedCompactSupport L p
  ell : CoefficientPrime p

variable (geo : Geometry
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
  («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
  («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi)
  («hGU» := hGU) («hsep» := hsep))
local notation "hQuotient" => geo.hQuotient
local notation "Qc" => geo.Qc
local notation "Tc" => geo.Tc
local notation "hReduced" => geo.hReduced
local notation "hOrbit" => geo.hOrbit
local notation "C" => geo.C
local notation "ell" => geo.ell
local notation "hs0" => (fun v : H => SourceMixedQuotientSchemeR8.Unitary.strict_square («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) v)
local notation "hpsi0" => SourceMixedQuotientSchemeR8.Unitary.intertwines («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x b hw
local notation "hf0" => SourceMixedFiberCoordinatesR8.Unitary.embedding_fixed («F» :=F) («L» :=L) («p» :=p) («n» :=n) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK)
local notation "hK0" => SourceMixedFiberCoordinatesR8.Unitary.subgroup_point («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK)
local notation "ha0" => SourceMixedFiberCoordinatesR8.Unitary.generator_point («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x b (f/r) hw
local notation "hinner0" => SourceMixedFiberCoordinatesR8.Unitary.normal_inner («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK)
local notation "hzero0" => SourceMixedFiberCoordinatesR8.Unitary.centralizer_zero («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) («hKL» :=hKL) («hn3» :=hn3)
local notation "hNH0" => SourceMixedFiberSchemeR8.Unitary.special_intersection_le F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
local notation "hCH0" => SourceMixedFiberSchemeR8.Unitary.centralizer_intersection_le F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi hKL hn3
local notation "full" => ConstantSkewLangFiberActionR8.action L (Fin n) p WF (f/r) b 1 Yfix C0 m
  NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower hK0 ha0
local notation "normal0" => ConstantSkewLangFiberActionR8.normalAction L (Fin n) p WF (f/r) b 1 Yfix C0 m
  NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower ha0 hNH0 hinner0
local notation "originalNormal" => (normal0).comp (((ee).prodCongr lower).toMonoidHom)

local notation "Xfix" => ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 m
  (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hReduced hOrbit

local notation "sv" => VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 f true 1 m
  (SourceMixedVaryingLangR8.Unitary.powerSymmetry («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x) hpower hQuotient ⟨0,hn⟩ hOrbit
local notation "av" => SourceMixedVaryingLangR8.Unitary.action («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x b (f/r) m hpower hQuotient
local notation "so" => VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF (f/r) b 1 Yfix C0 f true 1 m hQuotient ⟨0,hn⟩ hOrbit
local notation "ao" => SourceMixedVaryingReductionR8.Unitary.originalAction («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x b (f/r) m hQuotient

abbrev originalOperator := @TypeAUnitaryMixedMatchedR44.originalOperator

local notation "Roriginal" => originalOperator
  («h» := h) («hb» := hb) («hJordan» := hJordan) («hGU» := hGU) («hsep» := hsep)
  («U» := U) («hE2» := hE2) («hGrove» := hGrove) («rho» := rho) («hrho» := hrho)
  («chi» := chi) («hchi» := hchi) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («hgraphE» := hgraphE) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
local notation "rank" => V.splitRank D true + V.splitRank D false
local notation "selectedSeries" => ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi V D M eM s




/- Exact already checked trace definitions; all geometric and source data
are those of this same geo record and the same chosen original constituent. -/
local notation "normalTraceOriginal" => TypeAMixedTraceReuseR46.Unitary.normalTrace
  («hGU» := hGU) («hsep» := hsep)
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
  («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
  («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi)
  («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc)
  («hReduced» := hReduced) («hOrbit» := hOrbit)
  («C» := C) («ell» := ell)

local notation "varyingTraceOriginal" => TypeAMixedTraceReuseR46.Unitary.varyingTrace
  («hGU» := hGU) («hsep» := hsep)
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
  («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
  («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi)
  («hQuotient» := hQuotient) («hOrbit» := hOrbit)
  («C» := C) («ell» := ell)

local notation "ordinaryTraceOriginal" => TypeAMixedTraceReuseR46.Unitary.ordinaryTrace
  («hGU» := hGU) («hsep» := hsep)
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
  («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
  («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi)
  («hQuotient» := hQuotient) («hOrbit» := hOrbit)
  («C» := C) («ell» := ell)

attribute [local irreducible] TypeAUnitaryMixedSelectedGeometryR44.chosenData
attribute [local irreducible] TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator
attribute [local irreducible] SourceUnitaryRationalSubgroupR6.rationalM
attribute [local irreducible] TypeAUnitaryMixedMatchedR44.originalOperator

set_option backward.isDefEq.respectTransparency true in
/-- Normal-product BDR and ordinary DL clauses on these models; no final whole-action contraction or pair. -/
structure Input where
  support : SupportInput C
  isomorphism : IsomorphismTransportInput C
  integerTrace : IntegerTraceInput C
  product : HomogeneousQuotientFiniteProductInputR8.Statement L
  bdShift : ℕ
  BDR : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
        ∀ theta : Irr M, theta ∈ selectedSeries →
        FiniteBimoduleContractionR8.contract (normalTraceOriginal)
          (theta : M → ℂ) = fun g => (-1 : ℂ)^bdShift *
            FiniteBimoduleContractionR8.contract (varyingTraceOriginal) (theta : M → ℂ) g
  DL : ∀ theta : Irr M, theta ∈ selectedSeries →
        FiniteBimoduleContractionR8.contract (ordinaryTraceOriginal) (theta : M → ℂ) =
          fun g => (Roriginal theta.realization.closureCharacter g : ℂ)

set_option backward.isDefEq.respectTransparency true in
/-- Consume raw data for the original moved-orbit case, preserving the same selected witness. -/
theorem original_matched_of_input (Dinput : Input
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
  («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
  («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
  («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi)
  («hGU» := hGU) («hsep» := hsep) («geo» := geo))
    (u : Lˣ) (hu : weight L (inverseFrobenius F L) d n lam u ≠ 0)
    (hmoved : u⁻¹ * ((z).val * u⁻¹) ∉
      WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) d n lam))
    (hBrauer : ∀ (Kgroup : Type) [Group Kgroup] [Finite Kgroup], BrauerRealisationInput Kgroup) :
    ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
        chi.realization (SelectorStabilizerGeometryR2.automorphisms chi),
      P.pair.alpha.field = (beta).field ∧
      ∀ g : standardSU F K hquad n,
        (P.normalEquiv.symm g : P.ambient) ∈ P.lower ↔ g ∈ M := by
  exact TypeAUnitaryMixedMatchedR44.exists_original_matched
    («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
    («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
    («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
    («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
    («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
    («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
    («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
    («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
    («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi)
    («hGU» := hGU) («hsep» := hsep)
    («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc)
    («hReduced» := hReduced) («hOrbit» := hOrbit) («C» := C) («ell» := ell)
    Dinput.support Dinput.isomorphism Dinput.integerTrace Dinput.product
    u hu hmoved Dinput.bdShift Dinput.BDR Dinput.DL hBrauer

end Feit.TypeAUnitaryMixedRawInputR46
