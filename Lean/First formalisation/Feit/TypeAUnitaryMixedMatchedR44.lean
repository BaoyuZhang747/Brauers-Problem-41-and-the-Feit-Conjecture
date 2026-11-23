import Feit.TypeAUnitaryMixedSelectedGeometryR44
import Feit.TypeAUnitaryOriginalGraphScalarR44
import Feit.TypeAOriginalContractionReuseR44
import Feit.SourceMixedGraphComparisonR36
import Feit.SelectedGraphLowerInvariantR36
import Feit.SourceUnitaryRationalProperR6

/-! The actual original graph-present unitary proper-Levi matched conclusion.
Native source selection and nonsplit quotient data are constructed once from
the SAME original rho/chi. No desired beta, full action, power, packaged final contraction or
matched witness is an input. Precise normal-product BDR/DL source clauses and
actual common finite geometric models remain explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 10
namespace Feit.TypeAUnitaryMixedMatchedR44
private theorem transport_signed {N S M : Type} (e : N ≃ S)
    (chi : S → ℂ) (a : cyclotomicClosure)
    (R : (M → cyclotomicClosure) → N → cyclotomicClosure)
    (v w : M → cyclotomicClosure) (hv : v = w)
    (h : ∀ g, chi (e g) = (a * R v g : ℂ)) :
    ∀ g, chi g = (a * R w (e.symm g) : ℂ) := by
  subst w
  intro g
  simpa only [Equiv.apply_symm_apply] using h (e.symm g)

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
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (Qc : let originalGraph := (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 f hq hgraphE);
    let selectedOriginal := (TypeAUnitaryMixedSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi));
    let selectedGenerator := (TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («sel» := selectedOriginal));
    AlgebraicHomogeneousQuotientStatementR8.QuotientData L
  (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
  (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedGenerator).b) 1 ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
  (ConstantSkewSpecialLinearLangR8.constantInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) (f / (Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))) ((selectedGenerator).b) 1 (unitEmbedding iK.toRingHom (((selectedGenerator).x)).val.left.val) (SourceUnitaryLangDescentR6.solution F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1)))
variable (Tc : let originalGraph := (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 f hq hgraphE);
    let selectedOriginal := (TypeAUnitaryMixedSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi));
    let selectedGenerator := (TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («sel» := selectedOriginal));
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) selectedOriginal.c1 selectedOriginal.hc1 selectedOriginal.c2 selectedOriginal.hc2 chi;
    AlgebraicHomogeneousQuotientStatementR8.QuotientData L
  (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
  (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedGenerator).b) 1 ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1))
  (ConstantSkewSpecialLinearLangR8.imageInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) (f / (Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))) ((selectedGenerator).b) 1 (unitEmbedding iK.toRingHom (((selectedGenerator).x)).val.left.val) (SourceUnitaryLangDescentR6.solution F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1)
    ((SourceMixedQuotientSchemeR8.Unitary.action («F» :=F) («L» :=L) («p» :=p) («d» :=(FiniteTorusDualLabelsR3.commonLevel n)) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=(Classical.choose originalGraph)) («hgraph» :=(Classical.choose_spec originalGraph)) («chi» :=chi) («k» :=(f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))) («c1» :=((selectedOriginal).c1)) («hc1» :=((selectedOriginal).hc1)) («c2» :=((selectedOriginal).c2)) («hc2» :=((selectedOriginal).hc2)) («K» :=K) («hquad» :=hquad) («e» :=iK) («f» :=f) («hq» :=hq)) (CyclicQuotientActionExtension.powerElement (((SourceUnitaryMixedRegularFieldImageR8.B1 F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi)).subgroupOf (SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (Classical.choose originalGraph).val (Classical.choose_spec originalGraph)) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) hLang K hquad iK f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 ((selectedOriginal).c2) ((selectedOriginal).hc2) hLang K hquad iK f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) ((selectedGenerator).x)))))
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

variable (hReduced : let originalGraph := (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 f hq hgraphE);
    let selectedOriginal := (TypeAUnitaryMixedSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi));
    let selectedGenerator := (TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := (Classical.choose originalGraph)) («hgraph» := (Classical.choose_spec originalGraph)) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («sel» := selectedOriginal));
    IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) ((Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f (Classical.choose originalGraph) (Classical.choose_spec originalGraph) (f / Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) ((selectedOriginal).c1) ((selectedOriginal).hc1) ((selectedOriginal).c2) ((selectedOriginal).hc2) chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))) - 1)).X.left)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "Xfix" => ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 m
  (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hReduced hOrbit

local notation "sv" => VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 f true 1 m
  (SourceMixedVaryingLangR8.Unitary.powerSymmetry («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x) hpower hQuotient ⟨0,hn⟩ hOrbit
local notation "av" => SourceMixedVaryingLangR8.Unitary.action («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x b (f/r) m hpower hQuotient
local notation "so" => VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF (f/r) b 1 Yfix C0 f true 1 m hQuotient ⟨0,hn⟩ hOrbit
local notation "ao" => SourceMixedVaryingReductionR8.Unitary.originalAction («F» :=F) («L» :=L) («p» :=p) («d» :=d) («n» :=n) («lam» :=lam) («hn» :=hn) («hLang» :=hLang) («z» :=z) («hgraph» :=hgraph) («chi» :=chi) («k» :=k) («c1» :=c1) («hc1» :=hc1) («c2» :=c2) («hc2» :=hc2) («f» :=f) («hq» :=hq) («K» :=K) («hquad» :=hquad) («e» :=iK) x b (f/r) m hQuotient

def originalOperator : (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (standardSU F K hquad n → cyclotomicClosure) :=
  ({ toFun := fun coefficientValues groupElement => coefficientValues ((eN).symm groupElement), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl } :
    (rationalGroup F L D false → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (standardSU F K hquad n → cyclotomicClosure)).comp
    ((V.induction D).comp
      ({ toFun := fun coefficientValues lowerElement => coefficientValues (eM lowerElement), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
          (rationalGroup F L D true → cyclotomicClosure)))

local notation "Roriginal" => originalOperator
  («h» := h) («hb» := hb) («hJordan» := hJordan) («hGU» := hGU) («hsep» := hsep)
  («U» := U) («hE2» := hE2) («hGrove» := hGrove) («rho» := rho) («hrho» := hrho)
  («chi» := chi) («hchi» := hchi) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («hgraphE» := hgraphE) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
local notation "rank" => V.splitRank D true + V.splitRank D false
local notation "selectedSeries" => ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi V D M eM s



variable (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)

/- The original signed identity and lower invariance are opaque proof lemmas.
Their source data and conclusions are unchanged; no elaboration limit is raised. -/
private theorem original_signed (g : standardSU F K hquad n) :
    chi g = (-1 : ℂ)^rank * (Roriginal (beta).realization.closureCharacter g : ℂ) := by
  have hpull : (pullbackIrr eM beta).closureValue =
      fun v => (beta).realization.closureCharacter (eM v) := by
    funext v
    change (pullbackIrr eM beta).closureValue v = (beta).closureValue (eM v)
    apply Subtype.ext
    simp only [Irr.closureValue_coe, pullbackIrr_apply]
  have hh := transport_signed (eN).toEquiv (chi : _ → ℂ)
    (sign p psi V D) (V.induction D) _ _ hpull (sel).signed g
  simpa [originalOperator, ClassicalBlockRationalDLInterfaceR7.sign] using hh

private theorem original_lower_invariant :
    ∀ v : BB, ∀ u : M,
      beta ((lower).symm
        (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB v (lower u))) =
          beta u := by
  have hfix : ∀ v : BB, Irr.automorphism (act v.val) chi = chi := fun v => v.property.1
  exact SelectedGraphLowerInvariantR36.selected_lower_invariant
    sp act (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p) M B0 BB inf_le_right
    (SourceUnitaryMixedRegularCovarianceR8.lowerHom F L p d n lam hn hLang K hquad iK f hq z hgraph psi V
      hCovariance hConjugacy hEquivariance false true k 0 c1 c2 hc1 hc2)
    (SourceUnitaryMixedRegularCovarianceR8.lowerHom_val F L p d n lam hn hLang K hquad iK f hq z hgraph psi V
      hCovariance hConjugacy hEquivariance false true k 0 c1 c2 hc1 hc2) lower
    (by
      intro v
      exact congrArg Subtype.val
        (SourceMixedFixedCompactSupportR8.Unitary.lowerEquiv_toN
          («F» := F) («L» := L) («p» := p) («d» := d) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («f» := f) («hq» := hq)
          («z» := z) («hgraph» := hgraph) («chi» := chi) («k» := k) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2) v))
    chi beta (sel).whole_fixed hfix

/- The literal full action is given its final geometry type once, before
the large trace statements are elaborated. This is the same action, not an input. -/
private def originalFullAction :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
    OddDualityFiberGeometryR2.Ambient NN BB →* Aut (Xfix).obj := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
  exact full

local notation "fullOriginal" => originalFullAction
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

/- Local opacity preserves the constructed selected data, lower subgroup and
operator at the final generic calls; all mathematical declarations stay unchanged. -/
attribute [local irreducible] TypeAUnitaryMixedSelectedGeometryR44.chosenData
attribute [local irreducible] TypeAUnitaryMixedSelectedGeometryR44.chosenGenerator
attribute [local irreducible] SourceUnitaryRationalSubgroupR6.rationalM
attribute [local irreducible] originalOperator


/- Each exact trace is typed once over the original group and lower subgroup.
These definitions retain the same C, coefficient prime, geometry and actions. -/
private def originalNormalTrace :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
    (standardSU F K hquad n) × M → ℂ := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
  exact eulerTrace C Xfix ell originalNormal

local notation "normalTraceOriginal" => originalNormalTrace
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

private def originalVaryingTrace :
    (standardSU F K hquad n) × M → ℂ := by
  exact eulerTrace C sv ell av

local notation "varyingTraceOriginal" => originalVaryingTrace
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

private def originalOrdinaryTrace :
    (standardSU F K hquad n) × M → ℂ := by
  exact eulerTrace C so ell ao

local notation "ordinaryTraceOriginal" => originalOrdinaryTrace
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

private def originalFullTrace :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
    (standardSU F K hquad n) × M → ℂ := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
  exact fun v => eulerTrace C Xfix ell fullOriginal
    (OddDualityFiberGeometryR2.normalInclusion NN BB (ee v.1, lower v.2))

local notation "fullTraceOriginal" => originalFullTrace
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

/- The exact normal-product contraction calculation is opaque so that
the final whole-actor construction has a separate elaboration budget. -/
set_option backward.isDefEq.respectTransparency true in
private theorem original_contraction
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)
    (bdShift : ℕ)
    (hBDR : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
      ∀ theta : Irr M, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract (normalTraceOriginal)
        (theta : M → ℂ) = fun g => (-1 : ℂ)^bdShift *
          FiniteBimoduleContractionR8.contract (varyingTraceOriginal) (theta : M → ℂ) g)
    (hDL : ∀ theta : Irr M, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract (ordinaryTraceOriginal) (theta : M → ℂ) =
        fun g => (Roriginal theta.realization.closureCharacter g : ℂ)) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
    FiniteBimoduleContractionR8.contract
      fullTraceOriginal (beta : M → ℂ) =
      fun g => (-1 : ℂ)^(bdShift + rank) * chi g := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
  have hsigned (g : standardSU F K hquad n) :
      chi g = (-1 : ℂ)^rank * (Roriginal (beta).realization.closureCharacter g : ℂ) := by
    exact original_signed
      («hGU» := hGU) («hsep» := hsep)
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
      («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK)
      («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove)
      («psi» := psi) («V» := V) («U» := U) («hE2» := hE2) («rho» := rho) («hrho» := hrho)
      («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
      («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance)
      («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
      («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient)
      («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («hchi» := hchi) g
  have htrace : fullTraceOriginal =
      normalTraceOriginal := by
    funext v
    exact SourceMixedExplicitNormalActionR10.Unitary.eulerTrace_original_normal
      («F» := F) («L» := L) («p» := p) («d» := d) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («f» := f) («hq» := hq)
      («z» := z) («hgraph» := hgraph) («chi» := chi) («k» := k) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2)
       («x» := x) («b» := b) («m» := m) («hw» := hw) («ho» := ho) («hgen» := hgen) («hpower» := hpower)
      («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc) («hAmbient» := hReduced) («hOrbit» := hOrbit) C ell v
  have hred : FiniteBimoduleContractionR8.contract varyingTraceOriginal (beta : M → ℂ) =
      FiniteBimoduleContractionR8.contract ordinaryTraceOriginal (beta : M → ℂ) := by
    exact SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction
      («F» := F) («L» := L) («p» := p) («d» := d) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («f» := f) («hq» := hq)
      («z» := z) («hgraph» := hgraph) («chi» := chi) («k» := k) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2)
       x b (f / r) m hpower hQuotient hOrbit hProduct C hSupport hIso ell
        (beta : M → ℂ)
  have hsign : (-1 : ℂ)^rank * (-1 : ℂ)^rank = 1 := by rw [← mul_pow]; simp
  have hR (g : standardSU F K hquad n) :
      (Roriginal (beta).realization.closureCharacter g : ℂ) = (-1 : ℂ)^rank * chi g := by
    calc
      _ = 1 * (Roriginal (beta).realization.closureCharacter g : ℂ) := (one_mul _).symm
      _ = ((-1 : ℂ)^rank * (-1 : ℂ)^rank) *
          (Roriginal (beta).realization.closureCharacter g : ℂ) := by rw [hsign]
      _ = (-1 : ℂ)^rank * chi g := by rw [hsigned, mul_assoc]
  rw [htrace, hBDR beta (sel).in_series, hred, hDL beta (sel).in_series]
  funext g
  simp only [hR, pow_add, mul_assoc]

/- The same diagonal, properness and image proofs are separate opaque
lemmas, so the final generic constructor receives already typed arguments. -/
set_option backward.isDefEq.respectTransparency true in
private theorem original_diagonal :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
    ∀ cc : VirtualDiagonalCentralizer.centralizer NN,
      fullOriginal (VirtualDiagonalCentralizer.diagonalInclusion NN BB hC cc) = 1 := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
  exact SourceMixedExplicitNormalActionR10.Unitary.fullAction_diagonal
    («F» := F) («L» := L) («p» := p) («d» := d) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («f» := f) («hq» := hq)
    («z» := z) («hgraph» := hgraph) («chi» := chi) («k» := k) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2)
     («hKL» := hKL) («hn3» := hn3)
    («x» := x) («b» := b) («m» := m) («hw» := hw) («ho» := ho) («hgen» := hgen) («hpower» := hpower)
    («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc)

set_option backward.isDefEq.respectTransparency true in
private theorem original_proper
    (u : Lˣ) (hu : weight L (inverseFrobenius F L) d n lam u ≠ 0)
    (hmoved : u⁻¹ * ((z).val * u⁻¹) ∉
      WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) d n lam)) : NN ⊓ BB < NN := by
  have hProperOriginal : M < ⊤ :=
    SourceUnitaryRationalProperR6.subgroupM_proper F L d n lam hn hLang K hquad iK
      z hgraph hn3 u hu hmoved
  have hproper : NN ⊓ BB < NN := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have htop : M = ⊤ := by
      apply top_unique
      intro v _
      have hv : sp v ∈ NN ⊓ BB := by rw [heq]; exact ⟨v, rfl⟩
      have hpre : v ∈ (BB).comap sp := hv.2
      rw [(sel).lower_preimage] at hpre
      exact hpre
    exact hProperOriginal.ne htop
  exact hproper

set_option backward.isDefEq.respectTransparency true in
private theorem original_image : (NN ⊔ BB).map act = SelectorStabilizerGeometryR2.automorphisms chi := by
  rw [← (sel).upper_cover]
  exact (sel).full_image

set_option backward.isDefEq.respectTransparency true in
/-- Actual graph-present original unitary proper-Levi branch. The original
constituent constructs its fixed graph scalar, lower beta and smaller mixed
generator once. Only normal-product BDR and ordinary DL clauses are cited. -/
theorem exists_original_matched
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hInt : IntegerTraceInput C)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)
    (u : Lˣ) (hu : weight L (inverseFrobenius F L) d n lam u ≠ 0)
    (hmoved : u⁻¹ * ((z).val * u⁻¹) ∉
      WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) d n lam))
    (bdShift : ℕ)
    (hBDR : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi;
      ∀ theta : Irr M, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract (normalTraceOriginal)
        (theta : M → ℂ) = fun g => (-1 : ℂ)^bdShift *
          FiniteBimoduleContractionR8.contract (varyingTraceOriginal) (theta : M → ℂ) g)
    (hDL : ∀ theta : Irr M, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract (ordinaryTraceOriginal) (theta : M → ℂ) =
        fun g => (Roriginal theta.realization.closureCharacter g : ℂ))
    (hBrauer : ∀ (Kgroup : Type) [Group Kgroup] [Finite Kgroup], BrauerRealisationInput Kgroup) :
    ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
        chi.realization (SelectorStabilizerGeometryR2.automorphisms chi),
      P.pair.alpha.field = (beta).field ∧
      ∀ g : standardSU F K hquad n,
        (P.normalEquiv.symm g : P.ambient) ∈ P.lower ↔ g ∈ M := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad iK f hq z hgraph k c1 hc1 c2 hc2 chi
  have hrange (a0 : Ext) (g : standardSU F K hquad n) :
      ee (act a0 g) = conjugationAction NN a0 (ee g) := by
    apply Subtype.ext
    exact StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p a0 g
  have hbeta : ∀ v : BB, ∀ u : M,
      beta ((lower).symm
        (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB v (lower u))) =
          beta u := by
    exact original_lower_invariant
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
  have hfix : ∀ v : BB, Irr.automorphism (act v.val) chi = chi := fun v => v.property.1
  have hdiag := original_diagonal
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
  have hcontract : FiniteBimoduleContractionR8.contract
      fullTraceOriginal (beta : M → ℂ) =
      fun g => (-1 : ℂ)^(bdShift + rank) * chi g := by
    exact original_contraction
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
      («hReduced» := hReduced) («hOrbit» := hOrbit) («C» := C) («ell» := ell)
      hSupport hIso hProduct bdShift hBDR hDL
  have hproper := original_proper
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
    u hu hmoved
  have himage := original_image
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
  have hjoined : ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
      chi.realization (SelectorStabilizerGeometryR2.automorphisms chi),
      P.pair.alpha.field = (beta).field ∧
      ∀ g : standardSU F K hquad n,
        (P.normalEquiv.symm g : P.ambient) ∈ P.lower ↔ (ee g : Ext) ∈ BB := by
    rw [← himage]
    exact TypeAOriginalContractionReuseR44.matched_from_original_contraction
      (Fact.out : p.Prime) C hInt Xfix ell NN BB ee lower act hrange chi beta
      hC fullOriginal hdiag hproper hfix hbeta (sel).fields (bdShift + rank) hcontract hBrauer
  obtain ⟨P, hfield, hpreimage⟩ := hjoined
  refine ⟨P, hfield, ?_⟩
  intro g
  rw [hpreimage]
  change g ∈ (BB).comap sp ↔ g ∈ M
  rw [(sel).lower_preimage]


end Feit.TypeAUnitaryMixedMatchedR44
