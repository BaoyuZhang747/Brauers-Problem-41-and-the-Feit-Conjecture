import Feit.TypeALinearNoGraphRawInputR46
import Feit.SpecialLinearFiniteProductIntegralR8

/-! Construct the actual constant quotient geometry at the SAME original
chosenData/chosenFiber. Quotient objects and ambient reducedness are derived,
not supplied. The common finite model and its two original domains remain
explicit, as do the precise quotient/product/orbit inputs and designated
compact-support realization. No BDR/DL, trace or matched conclusion is assumed
or proved here. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.TypeALinearSelectedGeometryR69
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace QuotientConstruction
open AlgebraicHomogeneousQuotientStatementR8 ConstantSkewSpecialLinearLangR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (e : Equiv.Perm I)
  (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

/-- The quotient of the original constant product radical, with all finite-type
and closedness obligations discharged by existing native producers. -/
def constantQuotient (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L) :
    QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ radicalFactors L I w b e r)
      (constantInclusion L I p w k b e Y C0 r) :=
  Classical.choice (hQuotient _ _ _
    (ambient_finiteType L I r) (ambient_quasiCompact L I r) (ambient_affine L I r)
    (GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType L (Fin (r+1))
      (radicalFactors L I w b e r)
      (fun _ => SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L I w b e 0))
    (GroupSchemeFiniteProductGeometryR8.quasiCompact L (Fin (r+1))
      (radicalFactors L I w b e r)
      (fun _ => SpecialLinearSkewStrictFamilyR8.group_quasiCompact L I w b e 0))
    (constantInclusion_closed L I p w k b e Y C0 r))

/-- The quotient of the SAME image product, including the actual head twist. -/
def imageQuotient (sigma : Aut (ambient L I))
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L) :
    QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ imageFactors L I w b e r)
      (imageInclusion L I p w k b e Y C0 r sigma) :=
  Classical.choice (hQuotient _ _ _
    (ambient_finiteType L I r) (ambient_quasiCompact L I r) (ambient_affine L I r)
    (GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType L (Fin (r+1))
      (imageFactors L I w b e r)
      (fun _ => SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L I w b e 1))
    (GroupSchemeFiniteProductGeometryR8.quasiCompact L (Fin (r+1))
      (imageFactors L I w b e r)
      (fun _ => SpecialLinearSkewStrictFamilyR8.group_quasiCompact L I w b e 1))
    (imageInclusion_closed L I p w k b e Y C0 r sigma))
end QuotientConstruction

section Original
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


/-- The original selected no-graph Geometry, deriving both quotient objects and
ambient-product reducedness. This is not a construction of the separate raw
Input/BDR/DL provider or the original common finite model. -/
def selectedGeometry
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
    (C : PublishedCompactSupport L p) (ell : CoefficientPrime p) :
    TypeALinearNoGraphRawInputR46.Geometry
      («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
      («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
      («U» := U) («rho» := rho) («f» := f) («chi» := chi)
      («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
      («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
      («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
      («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
      («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
      («Kmodel» := Kmodel) («hGeneralLang» := hGeneralLang) («hDomainH» := hDomainH) («hDomainG» := hDomainG) where
  hQuotient := hQuotient
  Qc := QuotientConstruction.constantQuotient L (Fin n) p WF k b 1 Y C0 r hQuotient
  Tc := QuotientConstruction.imageQuotient L (Fin n) p WF k b 1 Y C0 r tail hQuotient
  hProduct := hProduct
  hReduced := SpecialLinearFiniteProductIntegralR8.product_reduced
    L (Fin n) ⟨0, hn⟩ (Fin (r+1))
  hOrbit := hOrbit
  C := C
  ell := ell

end Original
end Feit.TypeALinearSelectedGeometryR69
