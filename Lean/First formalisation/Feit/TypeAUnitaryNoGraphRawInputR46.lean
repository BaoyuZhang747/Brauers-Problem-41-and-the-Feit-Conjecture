import Feit.TypeAUnitaryNoGraphMatchedR44

/-! Exact raw original unitary no-graph geometric source inputs. Same selected
lower character and normalized fiber as the retained checked caller. This
package contains no final contraction, extension, full action, or matched
outcome. Actual quadratic/odd-cycle and source applicability remain explicit. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.TypeAUnitaryNoGraphRawInputR46
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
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
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "hW" => SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "D" => SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
local notation "eN" => standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK
local notation "M" => rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W
local notation "incl" => lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK


variable [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
  (hno : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∉StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "k0" => f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)

local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p

local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "r0" => Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)

variable (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
local notation "sel" => TypeAUnitaryNoGraphSelectedGeometryR44.chosenData
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («hSigned» := hSigned) («hGalois» := hGalois)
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
local notation "b" => true
local notation "c" => (sel).c
local notation "hc" => (sel).hc
local notation "k" => k0
local notation "r" => r0 - 1
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "LL" => rationalL F L d n lam hn hLang K hquad iK W
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "old" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang K hquad iK f
local notation "g0" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad iK
local notation "y0" => SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad iK g0
local notation "B0" => (LL).map reg ⊔ Subgroup.closure ({old, old} : Set Ext)
local notation "H" => ((LL).map reg).subgroupOf B0
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "UG" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0
local notation "LH" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "FH" => SourceLeviFrobeniusSchemeR8.Unitary.lowerF F L d n lam hn hLang p f hq W hW
local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1)
local notation "sigma" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k b 1)
local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "N" => (sp).range
local notation "Z" => VirtualDiagonalCentralizer.centralizer N
local instance specialNormal : (N).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp
  (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad iK n p f hq
local notation "eta" => SourceMixedFiberCoordinatesR8.Unitary.embedding
  («F» := F) («K» := K) («L» := L) («hquad» := hquad) («e» := iK) («n» := n) («p» := p) («f» := f) («hq» := hq)
local instance regularNormal : (H).Normal := Classical.choose
  (SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data
    F L d n lam hn hLang K hquad iK p f hq b k c hc (1 : M))

variable (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
  (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm)) (SourceLeviFrobeniusSchemeR8.Unitary.lowerF F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang p f hq (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)))
  (hDomainG : FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)) (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) (true) 1)))
local notation "fin" => TypeAUnitaryNoGraphSelectedGeometryR44.chosenFiber
  («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang)
  («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («f» := f) («hq» := hq) («chi» := chi)
  («hKL» := hKL) («hn3» := hn3) («sel» := sel) («Kmodel» := Kmodel)
  («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG)
local notation "l" => (fin).l
local notation "x" => (fin).x
local notation "AA" => (fin).actor
local notation "VV" => (fin).radical
local notation "Y" => FiniteFieldFixedMatricesR3.unitEmbedding iK.toRingHom
  (toGU F K hquad n ((l).val * y0)).val
local notation "tail" => AA (powerElement H x)
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad iK W p chi old old
local notation "beta" => (sel).beta
local notation "lower" => SourceNoGraphConstantActionR36.Unitary.lowerEquiv
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («p» := p) («f» := f) («hq» := hq) («k» := k) («c» := c) («hc» := hc) («chi» := chi)
local notation "hCactual" => SourceNoGraphConstantActionR36.Unitary.centralizer_le_stabilizer
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («p» := p) («f» := f) («k» := k) («c» := c) («hc» := hc)
  («chi» := chi) («hKL» := hKL) («hn3» := hn3)


structure Geometry where
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L
  Qc : let selectedOriginal := (TypeAUnitaryNoGraphSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («U» := U) («rho» := rho) («f» := f) («chi» := chi) («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi));
      let selectedFiber := (TypeAUnitaryNoGraphSelectedGeometryR44.chosenFiber («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («f» := f) («hq» := hq) («chi» := chi) («hKL» := hKL) («hn3» := hn3) («sel» := selectedOriginal) («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG));
      QuotientData L (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)) - 1))
      (∏ᶜ radicalFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) (true) 1 ((Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)) - 1))
      (constantInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) (true) 1 (FiniteFieldFixedMatricesR3.unitEmbedding iK.toRingHom
    (toGU F K hquad n ((((selectedFiber).l)).val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK (SourceUnitaryWholeWordRecognitionR8.inner F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (true) ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang K hquad iK)))).val) (SourceUnitaryLangDescentR6.solution F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)) - 1))
  Tc : let selectedOriginal := (TypeAUnitaryNoGraphSelectedGeometryR44.chosenData («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («U» := U) («rho» := rho) («f» := f) («chi» := chi) («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat) («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («hSigned» := hSigned) («hGalois» := hGalois) («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift) («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi));
      let selectedFiber := (TypeAUnitaryNoGraphSelectedGeometryR44.chosenFiber («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V) («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance) («f» := f) («hq» := hq) («chi» := chi) («hKL» := hKL) («hn3» := hn3) («sel» := selectedOriginal) («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG));
      QuotientData L (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)) - 1))
      (∏ᶜ imageFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) (true) 1 ((Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)) - 1))
      (imageInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) (true) 1 (FiniteFieldFixedMatricesR3.unitEmbedding iK.toRingHom
    (toGU F K hquad n ((((selectedFiber).l)).val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK (SourceUnitaryWholeWordRecognitionR8.inner F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (true) ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang K hquad iK)))).val) (SourceUnitaryLangDescentR6.solution F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)) - 1) (((selectedFiber).actor) (powerElement ((((rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (true) ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang K hquad iK f), (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (true) ((f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang K hquad iK f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) ((selectedFiber).x))))
  hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L
  hReduced : IsReduced (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)) - 1)).X.left
  hOrbit : ReducedOrbitImmersionInputR8.Statement L
  C : PublishedCompactSupport L p
  ell : CoefficientPrime p

variable (geo : Geometry
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («hSigned» := hSigned) («hGalois» := hGalois)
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
local notation "restricted" => SourceNoGraphConstantActionR36.Unitary.restrictedAction
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («p» := p) («k» := k) («c» := c) («hc» := hc)
  («f» := f) («hq» := hq) («chi» := chi) («l» := l) («r» := r) («x» := x) («A» := AA) («V» := VV)
  («hs» := (fin).restricts) («ho» := (fin).order) («hgen» := (fin).generates)
  («hpsi» := (fin).covariance) («hF» := (fin).fixed) («hpower» := (fin).power)
  («hK» := (fin).points) («ha» := (fin).word_points) («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc)
local notation "onOriginal" => SourceNoGraphConstantActionR36.Unitary.originalNormal
  («F» := F) («L» := L) («d» := d) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («p» := p) («k» := k) («c» := c) («hc» := hc)
  («f» := f) («hq» := hq) («chi» := chi) («l» := l) («r» := r) («x» := x) («A» := AA) («V» := VV)
  («hs» := (fin).restricts) («ho» := (fin).order) («hgen» := (fin).generates)
  («hpsi» := (fin).covariance) («hF» := (fin).fixed) («hpower» := (fin).power)
  («ha» := (fin).word_points) («hNH» := (fin).hNH) («hi» := (fin).inner)
  («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc)
local notation "originalMap" => (OddDualityFiberGeometryR2.normalInclusion N BB).comp
  ((ee).prodCongr lower).toMonoidHom

abbrev originalOperator := @TypeAUnitaryNoGraphMatchedR44.originalOperator

local notation "Roriginal" => originalOperator («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
local notation "rank" => V.splitRank D true + V.splitRank D false
local notation "selectedSeries" => ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi V D M eM s



abbrev projectionInput := @TypeAUnitaryNoGraphMatchedR44.projectionInput

local notation "Dprojection" => projectionInput
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («hSigned» := hSigned) («hGalois» := hGalois)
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
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («hSigned» := hSigned) («hGalois» := hGalois)
  («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
  («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
  («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG) («geo» := geo))
    (hNonSingle : ¬∃ scalarCandidate : Lˣ,
      scalarCandidate ∈ WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) d n lam) ∧
      ∀ a ∈ WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) d n lam),
        scalarCandidate⁻¹ * a ∈ WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) d n lam))
    (hBrauer : ∀ (Kgroup : Type) [Group Kgroup] [Finite Kgroup], BrauerRealisationInput Kgroup) :
    ∃ Q : CyclotomicMatchedPairRealization (standardSU F K hquad n)
        chi.realization (SelectorStabilizerGeometryR2.automorphisms chi),
      Q.pair.alpha.field = (beta).field ∧
      ∀ g : standardSU F K hquad n,
        (Q.normalEquiv.symm g : Q.ambient) ∈ Q.lower ↔ g ∈ M := by
  exact TypeAUnitaryNoGraphMatchedR44.exists_original_matched
    («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
    («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («psi» := psi) («V» := V)
    («U» := U) («rho» := rho) («f» := f) («chi» := chi)
    («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
    («hCycles» := hCycles) («hOddCycles» := hOddCycles) («hGrove» := hGrove) («hSigned» := hSigned) («hGalois» := hGalois)
    («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
    («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
    («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
    («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG)
    («hQuotient» := hQuotient) («Qc» := Qc) («Tc» := Tc) («hProduct» := hProduct)
    («hReduced» := hReduced) («hOrbit» := hOrbit) («C» := C) («ell» := ell)
    Dinput.support Dinput.isomorphism Dinput.integerTrace hNonSingle
    Dinput.bdShift Dinput.BDR Dinput.DL hBrauer

end Feit.TypeAUnitaryNoGraphRawInputR46
