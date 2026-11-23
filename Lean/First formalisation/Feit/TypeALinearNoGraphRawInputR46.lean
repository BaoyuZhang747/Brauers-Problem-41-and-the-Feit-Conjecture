import Feit.TypeALinearNoGraphMatchedR44

/-! Exact raw original no-graph geometric source inputs. Same selected lower
character and normalized fiber as the retained checked caller. This package
contains no final contraction, extension, full action, or matched outcome.
Concrete source applicability remains explicit. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.TypeALinearNoGraphRawInputR46
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct


variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top («K» :=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)

  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (U : NormalizedLinearSourceCharacterInterfaceR6.LinearSourceMap F L p psi
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L))
  (hE2 : NormalizedLinearSourceCharacterInterfaceR6.LinearPublishedEvaluation F L p psi h hb hJordan
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L) U)
  (rho : Irr (GeneralLinearGroup (Fin n) F)) (hrho : rho=U.character n hn lam)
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
  (hLift : PrimalRelativeNormalizerLiftInput («F» :=F) («L» :=L))
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi V)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "D" => SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
local notation "eN" => standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 
local notation "eM" => lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 
local notation "M" => rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang  W
local notation "incl" => lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 


variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hno : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)

local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "act" => StandardLinearRegularExtensionR8.action F n p


local notation "r0" => Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)


variable (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)
local notation "sel" => TypeALinearNoGraphSelectedGeometryR44.chosenData
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
  («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
  («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 HomogeneousSkewFiberSchemeIdentitiesR8
open CyclicQuotientActionExtension GroupSchemeFixedPointActionR8
open AlgebraicHomogeneousQuotientStatementR8 ConstantSkewSpecialLinearLangR8
open ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

local notation "d" => FiniteTorusDualLabelsR3.commonLevel n
local notation "b" => (sel).b
local notation "c" => (sel).c
local notation "hc" => (sel).hc
local notation "k" => k0
local notation "r" => r0 - 1
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "LL" => rationalL F L d n lam hn hLang W
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "old" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang
local notation "g0" => SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang
local notation "y0" => SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g0
local notation "B0" => (LL).map reg ⊔ Subgroup.closure ({old, old} : Set Ext)
local notation "H" => ((LL).map reg).subgroupOf B0
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "UG" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0
local notation "LH" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "FH" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq W hW
local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1)
local notation "sigma" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k b 1)
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "N" => (sp).range
local notation "Z" => VirtualDiagonalCentralizer.centralizer N
local instance specialNormal : (N).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardLinearRegularExtensionR8.special_conjugation F n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp
  (StandardLinearRegularExtensionR8.special_injective F n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "eta" => SourceMixedFiberCoordinatesR8.Linear.embedding
  («F» := F) («L» := L) («n» := n) («p» := p) («f» := f) («hq» := hq)
local instance regularNormal : (H).Normal := Classical.choose
  (SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data
    F L d n lam hn hLang p b k c hc (1 : M))

variable (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
  (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm)) (SourceLeviFrobeniusSchemeR8.Linear.lowerF F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang p f hq (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)))
  (hDomainG : let selectedOriginal := (TypeALinearNoGraphSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V) («U» := U) («rho» := rho) («f» := f) («chi» := chi) («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi));
    FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)) (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).b) 1)))
local notation "fin" => TypeALinearNoGraphSelectedGeometryR44.chosenFiber
  («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
  («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («f» := f) («hq» := hq) («chi» := chi)
  («hKL» := hKL) («hn3» := hn3) («sel» := sel) («Kmodel» := Kmodel)
  («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG)
local notation "l" => (fin).l
local notation "x" => (fin).x
local notation "AA" => (fin).actor
local notation "VV" => (fin).radical
local notation "Y" => FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
  (SpecialLinearGroup.toGL ((l).val * y0))
local notation "tail" => AA (powerElement H x)
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi old old
local notation "beta" => (sel).beta
local notation "lower" => SourceNoGraphConstantActionR36.Linear.lowerEquiv
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («p» := p) («b» := b) («k» := k) («c» := c) («hc» := hc) («chi» := chi)
local notation "hCactual" => SourceNoGraphConstantActionR36.Linear.centralizer_le_stabilizer
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («p» := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
  («chi» := chi) («hKL» := hKL) («hn3» := hn3)


structure Geometry where
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L
  Qc : let selectedOriginal := (TypeALinearNoGraphSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V) («U» := U) («rho» := rho) («f» := f) («chi» := chi) («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi));
      let selectedFiber := (TypeALinearNoGraphSelectedGeometryR44.chosenFiber («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («f» := f) («hq» := hq) («chi» := chi) («hKL» := hKL) («hn3» := hn3) («sel» := selectedOriginal) («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG));
      QuotientData L (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
      (∏ᶜ radicalFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedOriginal).b) 1 ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
      (constantInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).b) 1 (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
    (SpecialLinearGroup.toGL ((((selectedFiber).l)).val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang))))) (SourceLinearLangChoiceR6.conjugator F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
  Tc : let selectedOriginal := (TypeALinearNoGraphSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V) («U» := U) («rho» := rho) («f» := f) («chi» := chi) («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi));
      let selectedFiber := (TypeALinearNoGraphSelectedGeometryR44.chosenFiber («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («f» := f) («hq» := hq) («chi» := chi) («hKL» := hKL) («hn3» := hn3) («sel» := selectedOriginal) («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG));
      QuotientData L (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
      (∏ᶜ imageFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedOriginal).b) 1 ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
      (imageInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).b) 1 (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
    (SpecialLinearGroup.toGL ((((selectedFiber).l)).val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang))))) (SourceLinearLangChoiceR6.conjugator F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1) (((selectedFiber).actor) (powerElement ((((rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang), (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) ((selectedFiber).x))))
  hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L
  hReduced : IsReduced (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1)).X.left
  hOrbit : ReducedOrbitImmersionInputR8.Statement L
  C : PublishedCompactSupport L p
  ell : CoefficientPrime p

variable (geo : Geometry
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
  («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
  («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
  («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG))
local notation "hQuotient" => geo.hQuotient
local notation "Qc" => geo.Qc
local notation "Tc" => geo.Tc
local notation "hProduct" => geo.hProduct
local notation "hReduced" => geo.hReduced
local notation "hOrbit" => geo.hOrbit
local notation "C" => geo.C
local notation "ell" => geo.ell
local notation "Xfix" => geometry L (Fin n) p WF k b 1 Y C0 r tail hQuotient Qc Tc hReduced hOrbit
local notation "restricted" => SourceNoGraphConstantActionR36.Linear.restrictedAction
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («p» := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
  («f» := f) («hq» := hq) («chi» := chi) («l» := l) («r» := r) («x» := x) («A» := AA) («V» := VV)
  («hs» := (fin).restricts) («ho» := (fin).order) («hgen» := (fin).generates)
  («hpsi» := (fin).covariance) («hF» := (fin).fixed) («hpower» := (fin).power)
  («hK» := (fin).points) («ha» := (fin).word_points) («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc)
local notation "onOriginal" => SourceNoGraphConstantActionR36.Linear.originalNormal
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («p» := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
  («f» := f) («hq» := hq) («chi» := chi) («l» := l) («r» := r) («x» := x) («A» := AA) («V» := VV)
  («hs» := (fin).restricts) («ho» := (fin).order) («hgen» := (fin).generates)
  («hpsi» := (fin).covariance) («hF» := (fin).fixed) («hpower» := (fin).power)
  («ha» := (fin).word_points) («hNH» := (fin).hNH) («hi» := (fin).inner)
  («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc)
local notation "originalMap" => (OddDualityFiberGeometryR2.normalInclusion N BB).comp
  ((ee).prodCongr lower).toMonoidHom

abbrev originalOperator := @TypeALinearNoGraphMatchedR44.originalOperator

local notation "Roriginal" => originalOperator («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
local notation "rank" => V.splitRank D true + V.splitRank D false
local notation "selectedSeries" => ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi V D M eM s



abbrev projectionInput := @TypeALinearNoGraphMatchedR44.projectionInput

local notation "Dprojection" => projectionInput
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
  («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
  («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno)
  («hchi» := hchi) («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang)
  («hDomainH» := hDomainH) («hDomainG» := hDomainG)
  («hQuotient» := hQuotient) («hProduct» := hProduct) («hOrbit» := hOrbit)


structure Input where
  support : SupportInput C
  isomorphism : IsomorphismTransportInput C
  integerTrace : IntegerTraceInput C
  bdShift : ℕ
  BDR : ∀ theta : Irr M, theta ∈ selectedSeries →
        FiniteBimoduleContractionR8.contract (eulerTrace C Xfix ell onOriginal)
          (theta : M → ℂ) = fun g => (-1 : ℂ)^bdShift *
            FiniteBimoduleContractionR8.contract
              (eulerTrace C (Dprojection).source ell (Dprojection).sourceAction) (theta : M → ℂ) g
  DL : ∀ theta : Irr M, theta ∈ selectedSeries →
        FiniteBimoduleContractionR8.contract
          (eulerTrace C (Dprojection).target ell (Dprojection).targetAction) (theta : M → ℂ) =
            fun g => (Roriginal theta.realization.closureCharacter g : ℂ)

theorem original_matched_of_input (Dinput : Input
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
  («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
  («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
  («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG) («geo» := geo))
    (hNonSingle : ¬∃ scalarCandidate : Lˣ,
      scalarCandidate ∈ WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) d n lam) ∧
      ∀ a ∈ WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) d n lam),
        scalarCandidate⁻¹ * a ∈ WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) d n lam))
    (hBrauer : ∀ (Kgroup : Type) [Group Kgroup] [Finite Kgroup], BrauerRealisationInput Kgroup) :
    ∃ Q : CyclotomicMatchedPairRealization (SpecialLinearGroup (Fin n) F)
        chi.realization (SelectorStabilizerGeometryR2.automorphisms chi),
      Q.pair.alpha.field = (beta).field ∧
      ∀ g : SpecialLinearGroup (Fin n) F,
        (Q.normalEquiv.symm g : Q.ambient) ∈ Q.lower ↔ g ∈ M := by
  exact TypeALinearNoGraphMatchedR44.exists_original_matched
    («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
    («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
    («U» := U) («rho» := rho) («f» := f) («chi» := chi)
    («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
    («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
    («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
    («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
    («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
    («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG)
    («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc) («hProduct» := hProduct)
    («hReduced» := hReduced) («hOrbit» := hOrbit) («C» := C) («ell» := ell)
    Dinput.support Dinput.isomorphism Dinput.integerTrace hNonSingle
    Dinput.bdShift Dinput.BDR Dinput.DL hBrauer

end Feit.TypeALinearNoGraphRawInputR46
