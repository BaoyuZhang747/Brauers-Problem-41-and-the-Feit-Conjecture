import Feit.TypeALinearNoGraphSelectedGeometryR44
import Feit.SourceNoGraphConstantActionR36
import Feit.SourceNoGraphComparisonCoverR36
import Feit.ProperLeviProjectionInputR35
import Feit.E6ProperLeviSkewMatchedR43
import Feit.TypeASourceTransportR43
import Feit.SelectedGraphLowerInvariantR36
import Feit.SourceOriginalLeviGeometryR8

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxErrors 10
namespace Feit.TypeALinearNoGraphMatchedR44

/-- Internal coordinate join only. The original caller below constructs all
action, invariance, properness and contraction hypotheses from its same data. -/
private theorem matched_from_original_contraction
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
    (X : ClassicalCompactSupportInterfaceR8.Geometry k)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    {A Ns Ms : Type} [Group A] [Finite A] [Group Ns] [Finite Ns] [Group Ms] [Finite Ms]
    (N B : Subgroup A) [(N).Normal] (eN : Ns ≃* N) (eM : Ms ≃* (N ⊓ B : Subgroup A))
    (phi : A →* MulAut Ns)
    (he : ∀ a n, eN (phi a n) = conjugationAction N a (eN n))
    (chi : Irr Ns) (beta : Irr Ms)
    (hC : VirtualDiagonalCentralizer.centralizer N ≤ B)
    (action : OddDualityFiberGeometryR2.Ambient N B →* CategoryTheory.Aut X.obj)
    (hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer N,
      action (VirtualDiagonalCentralizer.diagonalInclusion N B hC c) = 1)
    (hproper : N ⊓ B < N)
    (hfix : ∀ b : B, Irr.automorphism (phi (b).val) chi = chi)
    (hbeta : ∀ b : B, ∀ m : Ms,
      beta ((eM).symm (CoprimeMultiplicitySourceGeometryR2.intersectionAction N B b (eM m))) = beta m)
    (hfields : chi.field ≤ (beta).field) (s : ℕ)
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun z : Ns × Ms => ClassicalCompactSupportInterfaceR8.eulerTrace C X ell action
        (OddDualityFiberGeometryR2.normalInclusion N B (eN z.1, eM z.2)))
      (beta : Ms → ℂ) = fun n => (-1 : ℂ)^s * chi n)
    (hBrauer : ∀ (Kgroup : Type) [Group Kgroup] [Finite Kgroup], BrauerRealisationInput Kgroup) :
    ∃ Q : CyclotomicMatchedPairRealization Ns chi.realization ((N ⊔ B).map phi),
      Q.pair.alpha.field = (beta).field ∧
      ∀ g : Ns, (Q.normalEquiv.symm g : Q.ambient) ∈ Q.lower ↔ (eN g : A) ∈ B := by
  let lower0 := SkewLeviOriginalContractionTransportR9.lowerEquiv N B eM
  let chiN := VirtualFiberProduct.pullbackIrr (eN).symm chi
  let betaM := VirtualFiberProduct.pullbackIrr lower0.symm beta
  have hupper (b : B) (n : N) : chiN (conjugationAction N (b).val n) = chiN n := by
    obtain ⟨n, rfl⟩ := (eN).surjective n
    simp only [chiN, VirtualFiberProduct.pullbackIrr_apply, ← he, MulEquiv.symm_apply_apply]
    exact (Irr.automorphism_eq_self_iff _ _).mp (hfix b) n
  have hlower (b : B) (m : (N).subgroupOf B) :
      betaM (conjugationAction ((N).subgroupOf B) b m) = betaM m := by
    simp only [betaM, VirtualFiberProduct.pullbackIrr_apply]
    change beta ((eM).symm (CoprimeMultiplicitySourceGeometryR2.intersectionAction N B b
      (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))) =
      beta ((eM).symm (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))
    simpa only [(eM).apply_symm_apply] using
      hbeta b ((eM).symm (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))
  let N0 := SkewLeviFiberCoverRestrictionR9.normal N B
  let B0 := SkewLeviFiberCoverRestrictionR9.lower N B
  let eCover := SkewLeviFiberCoverRestrictionR9.normalEquiv N B
  let chi0 := VirtualFiberProduct.pullbackIrr eCover chiN
  let beta0 := VirtualFiberProduct.pullbackIrr
    (SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv N B) betaM
  obtain ⟨Z, cZ, fZ, alpha, _, _, _, _, _, _, haction, P, _, hfield⟩ :=
    E6ProperLeviSkewMatchedR43.exists_matched_from_signed_contraction hp C hInt X ell N0 B0
      (SkewLeviFiberCoverRestrictionR9.normal_sup_lower N B)
      (SkewLeviCoverCharacterTransportR9.proper N B hproper)
      (SkewLeviFiberCoverRestrictionR9.centralizer_le_lower N B hC)
      (SkewLeviCoverCompactSupportR9.action X N B action)
      (SkewLeviCoverCompactSupportR9.diagonal_identity X N B action hC hdiag)
      s chi0 beta0
      (SkewLeviCoverCharacterTransportR9.upper_invariant N B chiN hupper)
      (SkewLeviCoverCharacterTransportR9.lower_invariant N B betaM hlower)
      (SkewLeviCoverCharacterTransportR9.fields N B chiN betaM
        (by simpa only [chiN, betaM, VirtualCentralizer.pullbackIrr_field] using hfields))
      (SkewLeviCoverCompactSupportR9.signed_contraction C X ell N B action chiN betaM s
        (SkewLeviOriginalContractionTransportR9.signed_contraction
          N B C X ell action eN eM chi beta s hcontract)) hBrauer
  letI : CommGroup Z := cZ
  letI : Finite Z := fZ
  let Q0 : CyclotomicMatchedPairRealization N0 chi0.realization (conjugationImage N0) := {
    ambient := CentralCocycleExtension.Extension N0 alpha
    normal := CentralCocycleExtension.normal N0 alpha
    lower := CentralCocycleExtension.lower N0 alpha B0
    normalEquiv := (CentralCocycleExtension.normalEquiv N0 alpha).symm
    actionGroup := conjugationImage (CentralCocycleExtension.normal N0 alpha)
    pair := P
    action_image := haction }
  let eOriginal := eCover.trans (eN).symm
  have htrace (z : N0) : chi0.realization.character z = chi.realization.character (eOriginal z) := by
    simp only [Irr.realization_character, chi0, chiN, VirtualFiberProduct.pullbackIrr_apply]
    rfl
  have hcompat (a : (N ⊔ B : Subgroup A)) (z : N0) :
      eOriginal (conjugationAction N0 a z) = phi a.val (eOriginal z) := by
    apply (eN).injective
    change eN ((eN).symm (conjugationAction N a.val (eCover z))) =
      eN (phi a.val ((eN).symm (eCover z)))
    rw [(eN).apply_symm_apply, he, (eN).apply_symm_apply]
  have himage : (conjugationImage N0).map (MulAut.congr eOriginal).toMonoidHom =
      (N ⊔ B).map phi := by
    rw [conjugationImage_map_congr N0 eOriginal (phi.comp (N ⊔ B).subtype) hcompat]
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x).val, (x).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let Q := TypeASourceTransportR43.onEquiv Q0 chi.realization eOriginal htrace
    ((N ⊔ B).map phi) himage
  refine ⟨Q, ?_, ?_⟩
  · change P.alpha.field = (beta).field
    exact hfield.trans (by simp only [beta0, betaM, VirtualCentralizer.pullbackIrr_field])
  · intro g
    rfl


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
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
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
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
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
  (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
  (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
  (U := U) (rho := rho) (f := f) (chi := chi)
  (hE2 := hE2) (hrho := hrho) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
  (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois)
  (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
  (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hchi)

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
  (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)
local instance regularNormal : (H).Normal := Classical.choose
  (SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data
    F L d n lam hn hLang p b k c hc (1 : M))

variable (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
  (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm)) (SourceLeviFrobeniusSchemeR8.Linear.lowerF F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang p f hq (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)))
  (hDomainG : let selectedOriginal := (TypeALinearNoGraphSelectedGeometryR44.chosenData (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V) (U := U) (rho := rho) (f := f) (chi := chi) (hE2 := hE2) (hrho := hrho) (hEval := hEval) (hColumn := hColumn) (hNat := hNat) (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift) (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hchi));
    FiniteModelSteinbergR11.Domain Kmodel L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)) (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).b) 1)))
local notation "fin" => TypeALinearNoGraphSelectedGeometryR44.chosenFiber
  (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn) (hLang := hLang)
  (psi := psi) (V := V) (hCovariance := hCovariance) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (f := f) (hq := hq) (chi := chi)
  (hKL := hKL) (hn3 := hn3) («sel» := sel) (Kmodel := Kmodel)
  (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG)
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
  (F := F) (L := L) («d» := d) (n := n) (lam := lam) (hn := hn)
  (hLang := hLang) (p := p) («b» := b) («k» := k) («c» := c) («hc» := hc) (chi := chi)
local notation "hCactual" => SourceNoGraphConstantActionR36.Linear.centralizer_le_stabilizer
  (F := F) (L := L) («d» := d) (n := n) (lam := lam) (hn := hn)
  (hLang := hLang) (p := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
  (chi := chi) (hKL := hKL) (hn3 := hn3)

variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
  (Qc : let selectedOriginal := (TypeALinearNoGraphSelectedGeometryR44.chosenData (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V) (U := U) (rho := rho) (f := f) (chi := chi) (hE2 := hE2) (hrho := hrho) (hEval := hEval) (hColumn := hColumn) (hNat := hNat) (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift) (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hchi));
    let selectedFiber := (TypeALinearNoGraphSelectedGeometryR44.chosenFiber (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V) (hCovariance := hCovariance) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (f := f) (hq := hq) (chi := chi) (hKL := hKL) (hn3 := hn3) («sel» := selectedOriginal) (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG));
    QuotientData L (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
    (∏ᶜ radicalFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedOriginal).b) 1 ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
    (constantInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).b) 1 (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
  (SpecialLinearGroup.toGL ((((selectedFiber).l)).val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang))))) (SourceLinearLangChoiceR6.conjugator F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1)))
  (Tc : let selectedOriginal := (TypeALinearNoGraphSelectedGeometryR44.chosenData (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V) (U := U) (rho := rho) (f := f) (chi := chi) (hE2 := hE2) (hrho := hrho) (hEval := hEval) (hColumn := hColumn) (hNat := hNat) (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois) (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift) (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno) (hchi := hchi));
    let selectedFiber := (TypeALinearNoGraphSelectedGeometryR44.chosenFiber (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V) (hCovariance := hCovariance) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (f := f) (hq := hq) (chi := chi) (hKL := hKL) (hn3 := hn3) («sel» := selectedOriginal) (Kmodel := Kmodel) (hGeneralLang := hGeneralLang) (hDomainH := hDomainH) (hDomainG := hDomainG));
    QuotientData L (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
    (∏ᶜ imageFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((selectedOriginal).b) 1 ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1))
    (imageInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam).symm) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).b) 1 (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
  (SpecialLinearGroup.toGL ((((selectedFiber).l)).val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang))))) (SourceLinearLangChoiceR6.conjugator F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1) (((selectedFiber).actor) (powerElement ((((rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang), (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn ((selectedOriginal).b) ((f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi))) ((selectedOriginal).c) ((selectedOriginal).hc) hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) ((selectedFiber).x)))))
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)
  (hReduced : IsReduced (∏ᶜ ambientFactors L (Fin n) ((Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)) - 1)).X.left)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
  (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)

local notation "Xfix" => geometry L (Fin n) p WF k b 1 Y C0 r tail hQuotient Qc Tc hReduced hOrbit
local notation "restricted" => SourceNoGraphConstantActionR36.Linear.restrictedAction
  (F := F) (L := L) («d» := d) (n := n) (lam := lam) (hn := hn)
  (hLang := hLang) (p := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
  (f := f) (hq := hq) (chi := chi) («l» := l) («r» := r) («x» := x) (A := AA) (V := VV)
  (hs := (fin).restricts) (ho := (fin).order) (hgen := (fin).generates)
  (hpsi := (fin).covariance) (hF := (fin).fixed) (hpower := (fin).power)
  (hK := (fin).points) (ha := (fin).word_points) (hQuotient := hQuotient) (Qc := Qc) (Tc := Tc)
local notation "onOriginal" => SourceNoGraphConstantActionR36.Linear.originalNormal
  (F := F) (L := L) («d» := d) (n := n) (lam := lam) (hn := hn)
  (hLang := hLang) (p := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
  (f := f) (hq := hq) (chi := chi) («l» := l) («r» := r) («x» := x) (A := AA) (V := VV)
  (hs := (fin).restricts) (ho := (fin).order) (hgen := (fin).generates)
  (hpsi := (fin).covariance) (hF := (fin).fixed) (hpower := (fin).power)
  (ha := (fin).word_points) (hNH := (fin).hNH) (hi := (fin).inner)
  (hQuotient := hQuotient) (Qc := Qc) (Tc := Tc)
local notation "originalMap" => (OddDualityFiberGeometryR2.normalInclusion N BB).comp
  ((ee).prodCongr lower).toMonoidHom

def originalOperator : (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (SpecialLinearGroup (Fin n) F → cyclotomicClosure) :=
  ({ toFun := fun t g => t ((eN).symm g), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl } :
    (rationalGroup F L D false → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (SpecialLinearGroup (Fin n) F → cyclotomicClosure)).comp
    ((V.induction D).comp
      ({ toFun := fun t m => t (eM m), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
          (rationalGroup F L D true → cyclotomicClosure)))

local notation "Roriginal" => originalOperator (F := F) (L := L) (p := p)
  (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
local notation "rank" => V.splitRank D true + V.splitRank D false
local notation "selectedSeries" => ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi V D M eM s



/-- The actual positive-power varying-radical projection on the original
normal and Levi coordinates. This is constructed, never a comparison input.
The source recipe is reused as plain terms; no diagnostic theorem is imported. -/
def projectionInput : CompactSupportEquivariantContextR9.Input L
    ((SpecialLinearGroup (Fin n) F) × M) := by
  let jM0 := Subgroup.inclusion (inf_le_inf_left N (show BB ≤ B0 from inf_le_right))
  let j0 := jM0.comp (lower).toMonoidHom
  let jH := (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N B0 H (fin).hNH).comp j0
  let etaM := (eta0).comp (M).subtype
  let s0 := fun m : M => VV (jH m)
  have hs0 : ∀ m : M,
      HomogeneousQuotientTranslationsR8.Normalizes L
        (i := SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF k b 1 Y C0 0)
        (etaM m) (s0 m).hom := by
    intro m
    have hh := HomogeneousLangFiberProductActionR8.normalizes_of_inner
      L eta AA (fun v => VV v) (fin).restricts
      (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B0 (j0 m))
      (jH m) ((fin).inner (j0 m))
    have hpoint : eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B0 (j0 m)) =
        etaM m := by
      change eta (ee m.val) = eta0 m.val
      exact (SourceMixedFiberCoordinatesR8.Linear.embedding_special (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) m.val
    simpa only [hpoint] using hh
  have ha0 : ∀ g : (SpecialLinearGroup (Fin n) F), eta0 g ≫ (FF).hom.hom = eta0 g := by
    intro g
    have hp : eta (ee g) = eta0 g := (SourceMixedFiberCoordinatesR8.Linear.embedding_special (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) g
    have hg := (fin).fixed (ee g)
    change eta (ee g) ≫ (FF).hom.hom = eta (ee g) at hg
    exact (congrArg (fun z => z ≫ (FF).hom.hom) hp.symm).trans (hg.trans hp)
  have hm0 : ∀ m : M, etaM m ≫ (FF).hom.hom = etaM m := by
    intro m
    exact ha0 m.val
  let Gvary := VaryingSkewSpecialLinearLangR8.ambient L (Fin n)
  let Hvary := VaryingSkewSpecialLinearLangR8.radicals L (Fin n) WF b 1 r
  let Jhead := VaryingSkewSpecialLinearLangR8.head L (Fin n) WF false 1
  let ivary := VaryingSkewSpecialLinearLangR8.inclusions L (Fin n) p WF k b 1 Y C0 r
  let ihead := VaryingSkewSpecialLinearLangR8.headInclusion L (Fin n) p WF C0 f false 1
  let hiClosed := fun jRad : Fin (r+1) =>
    SpecialLinearSkewStrictFamilyR8.inclusion_closed L (Fin n) p WF k b 1 Y C0 jRad.val
  let hjClosed := SpecialLinearSkewStrictFamilyR8.inclusion_closed L (Fin n) p WF f false 1 1 C0 1
  let hft := SpecialLinearStrictAlgebraicR8.ambient_locallyOfFiniteType L (Fin n)
  let hqc := SpecialLinearStrictAlgebraicR8.ambient_quasiCompact L (Fin n)
  let haff := SpecialLinearStrictAlgebraicR8.ambient_isAffine L (Fin n)
  let hHft := fun jRad : Fin (r+1) =>
    SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L (Fin n) WF b 1 jRad.val
  let hHqc := fun jRad : Fin (r+1) =>
    SpecialLinearSkewStrictFamilyR8.group_quasiCompact L (Fin n) WF b 1 jRad.val
  let hJft := SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L (Fin n) WF false 1 1
  let hJqc := SpecialLinearSkewStrictFamilyR8.group_quasiCompact L (Fin n) WF false 1 1
  let Qvary := VaryingSkewLangReductionR8.radicalQuotient L (Fin n) p WF k b 1 Y C0 r hQuotient
  let Rhead := VaryingSkewLangReductionR8.headQuotient L (Fin n) p WF C0 f false 1 hQuotient
  let sigma0 := AA (CyclicQuotientActionExtension.powerElement H x)
  let psi0 := VaryingSkewSpecialLinearLangR8.psi L (Fin n) p k b 1 Y
  have hpower0 : psi0 ^ (r+1) = FF ≫ sigma0.hom := by
    have hp := (fin).power
    dsimp only [StandardRegularPrimeSchemeR8.Linear.morphism,
      StandardRegularPrimeSchemeR8.Unitary.morphism, CategoryTheory.End.of] at hp
    change psi0 ^ (r+1) = FF ≫ sigma0.hom at hp
    exact hp
  let wrap0 := VaryingSkewSpecialLinearLangR8.wrap L (Fin n) p WF k b 1 Y C0 f false 1 r sigma0 hpower0
  let steps0 := VaryingSkewSpecialLinearLangR8.steps L (Fin n) p WF k b 1 r
  let hwrap := SpecialLinearSkewStrictWrapR8.wrap_square L (Fin n) p WF k b 1 Y C0 f false 1 r sigma0 hpower0
  let hsteps := fun jRad : Fin r => SpecialLinearSkewStrictFamilyR8.transition_square L (Fin n) p WF k b 1 Y C0 jRad.val
  let originalStep := VaryingSkewLangReductionR8.originalStep L (Fin n) p WF k b 1 Y C0 f false 1 r
  let originalSquare := VaryingSkewLangReductionR8.original_square L (Fin n) p WF k b 1 Y C0 f false 1 r
  let Qproduct := VaryingSkewSpecialLinearLangR8.sourceQuotient L (Fin n) p WF k b 1 Y C0 r hQuotient
  let Rproduct := VaryingSkewSpecialLinearLangR8.targetQuotient L (Fin n) p WF k b 1 Y C0 f false 1 r hQuotient
  let Pproduct := VaryingSkewSpecialLinearLangR8.intersectionQuotient L (Fin n) p WF k b 1 Y C0 f false 1 r hQuotient
  let Sproduct := VaryingSkewLangReductionR8.intersectionProductQuotient L (Fin n) p WF k b 1 Y C0 f false 1 r hQuotient
  let cH := fun jRad : Fin (r+1) => fun m : M =>
    SpecialLinearVaryingImageNormalizerR8.action L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 jRad.val m
  let cHead := fun m : M =>
    SpecialLinearVaryingImageNormalizerR8.targetAction L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 f false 1 m
  let hcH := fun jRad : Fin (r+1) =>
    SpecialLinearVaryingImageNormalizerR8.normalizes L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 jRad.val
  let hcHead := SpecialLinearVaryingImageNormalizerR8.target_normalizes_fixed
    L (Fin n) p WF k b 1 Y C0 etaM s0 hs0 f false 1 hm0
  let iProduct := VaryingSkewSpecialLinearLangR8.radicalInclusion L (Fin n) p WF k b 1 Y C0 r
  let jProduct := VaryingSkewSpecialLinearLangR8.targetInclusion L (Fin n) p WF k b 1 Y C0 f false 1 r
  let hiProduct := VaryingSkewSpecialLinearLangR8.radicalInclusion_closed L (Fin n) p WF k b 1 Y C0 r
  let hjProduct := VaryingSkewSpecialLinearLangR8.targetInclusion_closed L (Fin n) p WF k b 1 Y C0 f false 1 r
  let hpft := ConstantSkewSpecialLinearLangR8.ambient_finiteType L (Fin n) r
  let hpqc := ConstantSkewSpecialLinearLangR8.ambient_quasiCompact L (Fin n) r
  let hpaff := ConstantSkewSpecialLinearLangR8.ambient_affine L (Fin n) r
  have hOrbitProduct : LocallyClosedSchemeFactorR8.Factorization
      (HomogeneousQuotientIntersectionMapR8.orbit L iProduct jProduct Qproduct Rproduct Pproduct).left := by
    have he := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq L iProduct jProduct
      Qproduct Rproduct hiProduct hjProduct hpft hpqc hpaff hQuotient
    exact he ▸ HomogeneousQuotientOrbitR8.canonicalFactor L iProduct jProduct hiProduct hjProduct
      hpft hpqc hpaff hQuotient Qproduct Rproduct
      (SpecialLinearFiniteProductIntegralR8.product_reduced L (Fin n) ⟨0, hn⟩ (Fin (r+1))) hOrbit
  have hOrbitOriginal : LocallyClosedSchemeFactorR8.Factorization
      (HomogeneousQuotientSkewOrbitCoordinatesR8.initialOrbit L r Gvary Hvary Jhead ivary ihead
        hiClosed hjClosed hft hqc haff hQuotient Qvary Rhead).left := by
    have he := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq L (ivary 0) ihead
      (Qvary 0) Rhead (hiClosed 0) hjClosed hft hqc haff hQuotient
    change LocallyClosedSchemeFactorR8.Factorization
      (HomogeneousQuotientIntersectionMapR8.orbit L (ivary 0) ihead (Qvary 0) Rhead
        (HomogeneousQuotientOrbitR8.intersectionQuotient L (ivary 0) ihead
          (hiClosed 0) hjClosed hft hqc haff hQuotient)).left
    rw [← he]
    exact HomogeneousQuotientOrbitR8.canonicalFactor L (ivary 0) ihead (hiClosed 0) hjClosed
      hft hqc haff hQuotient (Qvary 0) Rhead
      (SpecialLinearPolynomialQuotientR8.ambient_reduced L (Fin n) ⟨0, hn⟩) hOrbit
  let Dprojection := ProperLeviProjectionInputR35.traceInput («N» := (SpecialLinearGroup (Fin n) F)) («M» := M)
    L r Gvary Hvary Jhead ivary ihead hiClosed hjClosed hft hqc haff
    hHft hHqc hJft hJqc hQuotient Qvary Rhead sigma0 psi0 wrap0 steps0 hwrap hsteps
    FF originalStep originalSquare hpower0 Qproduct Rproduct Pproduct Sproduct hProduct
    eta0 etaM ha0 hm0 cH cHead hcH hcHead hOrbitProduct hOrbitOriginal
  exact Dprojection


local notation "Dprojection" => projectionInput
  (h := h) (hb := hb) (hJordan := hJordan) (F := F) (L := L) (p := p)
  (n := n) (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
  (U := U) (rho := rho) (f := f) (chi := chi)
  (hE2 := hE2) (hrho := hrho) (hEval := hEval) (hColumn := hColumn) (hNat := hNat)
  (hCycles := hCycles) (hSigned := hSigned) (hGalois := hGalois)
  (hCovariance := hCovariance) (hPartition := hPartition) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (hNormalizer := hNormalizer) (hLift := hLift)
  (hAmbient := hAmbient) (hKL := hKL) (hn3 := hn3) (hq := hq) (hno := hno)
  (hchi := hchi) (Kmodel := Kmodel) (hGeneralLang := hGeneralLang)
  (hDomainH := hDomainH) (hDomainG := hDomainG)
  (hQuotient := hQuotient) (hProduct := hProduct) (hOrbit := hOrbit)

/-- The original linear no-pure-graph proper-Levi branch. The original
published rho and chi select beta and the regular generator exactly once;
the finite model selects the exact normalized fiber exactly once. Its full
action, scalar identity and positive-power projection are constructed above.

Only normal-product BDR comparison and ordinary DL induction are cited
cohomological clauses. Neither a full-actor comparison, a matched pair,
lower invariance, properness nor the selected signed contraction is assumed.
This theorem covers the linear no-graph proper-Levi branch only. -/
theorem exists_original_matched
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hInt : IntegerTraceInput C)
    (hNonSingle : ¬∃ scalarCandidate : Lˣ,
      scalarCandidate ∈ WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) d n lam) ∧
      ∀ a ∈ WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) d n lam),
        scalarCandidate⁻¹ * a ∈ WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) d n lam))
    (bdShift : ℕ)
    (hBDR : ∀ theta : Irr M, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract (eulerTrace C Xfix ell onOriginal)
        (theta : M → ℂ) = fun g => (-1 : ℂ)^bdShift *
          FiniteBimoduleContractionR8.contract
            (eulerTrace C (Dprojection).source ell (Dprojection).sourceAction) (theta : M → ℂ) g)
    (hDL : ∀ theta : Irr M, theta ∈ selectedSeries →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (Dprojection).target ell (Dprojection).targetAction) (theta : M → ℂ) =
          fun g => (Roriginal theta.realization.closureCharacter g : ℂ))
    (hBrauer : ∀ (Kgroup : Type) [Group Kgroup] [Finite Kgroup], BrauerRealisationInput Kgroup) :
    ∃ Q : CyclotomicMatchedPairRealization (SpecialLinearGroup (Fin n) F)
        chi.realization (SelectorStabilizerGeometryR2.automorphisms chi),
      Q.pair.alpha.field = (beta).field ∧
      ∀ g : SpecialLinearGroup (Fin n) F,
        (Q.normalEquiv.symm g : Q.ambient) ∈ Q.lower ↔ g ∈ M := by
  have hrange (a : Ext) (g : SpecialLinearGroup (Fin n) F) :
      ee (act a g) = conjugationAction N a (ee g) := by
    apply Subtype.ext
    exact StandardLinearRegularExtensionR8.special_conjugation F n p a g
  have hpull : (pullbackIrr eM beta).closureValue =
      fun m => (beta).realization.closureCharacter (eM m) := by
    funext m
    change (pullbackIrr eM beta).closureValue m = (beta).closureValue (eM m)
    apply Subtype.ext
    simp only [Irr.closureValue_coe, pullbackIrr_apply]
  have hsigned (g : SpecialLinearGroup (Fin n) F) :
      chi g = (-1 : ℂ)^rank * (Roriginal (beta).realization.closureCharacter g : ℂ) := by
    have h := (sel).signed ((eN).symm g)
    rw [MulEquiv.apply_symm_apply, hpull] at h
    simpa [originalOperator, ClassicalBlockRationalDLInterfaceR7.sign] using h
  have hfix : ∀ v : BB, Irr.automorphism (act v.val) chi = chi := fun v => v.property.1
  have hlower_to_normal := SourceNoGraphConstantActionR36.Linear.lower_to_normal
    (F := F) (L := L) («d» := d) (n := n) (lam := lam) (hn := hn)
    (hLang := hLang) (p := p) («b» := b) («k» := k) («c» := c) («hc» := hc) (chi := chi)
  have hbeta := SelectedGraphLowerInvariantR36.selected_lower_invariant
    sp act (StandardLinearRegularExtensionR8.special_conjugation F n p) M B0 BB inf_le_right
    (SourceLinearOrbitRegularCovarianceR8.lowerHom F L p d n lam hn hLang psi V
      hCovariance hConjugacy hEquivariance b b k k c c hc hc)
    (SourceLinearOrbitRegularCovarianceR8.lowerHom_val F L p d n lam hn hLang psi V
      hCovariance hConjugacy hEquivariance b b k k c c hc hc) lower
    (by intro u; exact congrArg Subtype.val (hlower_to_normal u))
    chi beta (sel).whole_fixed hfix
  have hdiag : ∀ z : Z,
      restricted (VirtualDiagonalCentralizer.diagonalInclusion N BB hCactual z) = 1 := by
    intro z
    exact SourceNoGraphConstantActionR36.Linear.diagonal_identity
      (F := F) (L := L) («d» := d) (n := n) (lam := lam) (hn := hn)
      (hLang := hLang) (p := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
      (f := f) (hq := hq) (chi := chi) («l» := l) («r» := r) («x» := x) (A := AA) (V := VV)
      (hs := (fin).restricts) (ho := (fin).order) (hgen := (fin).generates)
      (hpsi := (fin).covariance) (hF := (fin).fixed) (hpower := (fin).power)
      (hK := (fin).points) (ha := (fin).word_points)
      (hQuotient := hQuotient) (Qc := Qc) (Tc := Tc)
      (hKL := hKL) (hn3 := hn3) (hC := (fin).hC) (hCH := (fin).hCH) (hzero := (fin).scalar) z
  have htrace : (fun z => eulerTrace C Xfix ell restricted (originalMap z)) =
      eulerTrace C Xfix ell onOriginal := by
    funext z
    exact (SourceNoGraphConstantActionR36.Linear.original_normal_trace
      (F := F) (L := L) («d» := d) (n := n) (lam := lam) (hn := hn)
      (hLang := hLang) (p := p) («b» := b) («k» := k) («c» := c) («hc» := hc)
      (f := f) (hq := hq) (chi := chi) («l» := l) («r» := r) («x» := x) (A := AA) (V := VV)
      (hs := (fin).restricts) (ho := (fin).order) (hgen := (fin).generates)
      (hpsi := (fin).covariance) (hF := (fin).fixed) (hpower := (fin).power)
      (hK := (fin).points) (ha := (fin).word_points)
      (hQuotient := hQuotient) (Qc := Qc) (Tc := Tc)
      (hNH := (fin).hNH) (hi := (fin).inner) (hAmbient := hReduced) (hOrbit := hOrbit)
      (C := C) (ell := ell) z).symm
  have hBDRrestricted := fun (theta : Irr M) (htheta : theta ∈ selectedSeries) =>
    (congrArg (fun tc => FiniteBimoduleContractionR8.contract tc (theta : M → ℂ)) htrace).trans
      (hBDR theta htheta)
  have hcomparison := ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
    (Fact.out : p.Prime) C hSupport hIso ell Xfix restricted originalMap Dprojection
    Roriginal selectedSeries bdShift hBDRrestricted hDL beta (sel).in_series
  have hsign : (-1 : ℂ)^rank * (-1 : ℂ)^rank = 1 := by
    rw [← mul_pow]
    simp
  have hR (g : SpecialLinearGroup (Fin n) F) :
      (Roriginal (beta).realization.closureCharacter g : ℂ) = (-1 : ℂ)^rank * chi g := by
    calc
      (Roriginal (beta).realization.closureCharacter g : ℂ) =
          1 * (Roriginal (beta).realization.closureCharacter g : ℂ) := (one_mul _).symm
      _ = ((-1 : ℂ)^rank * (-1 : ℂ)^rank) *
          (Roriginal (beta).realization.closureCharacter g : ℂ) := by rw [hsign]
      _ = (-1 : ℂ)^rank * chi g := by rw [hsigned, mul_assoc]
  have hcontract : FiniteBimoduleContractionR8.contract
      (fun z => eulerTrace C Xfix ell restricted (originalMap z)) (beta : M → ℂ) =
      fun g => (-1 : ℂ)^(bdShift + rank) * chi g := by
    refine hcomparison.trans ?_
    funext g
    simp only [hR, pow_add, mul_assoc]
  have hProperOriginal : M < ⊤ := by
    obtain ⟨i, j, hij⟩ := SourceOriginalLeviGeometryR8.orbit_separation
      L (scalarFrobenius F L) d n lam hn hNonSingle
    exact rationalM_proper F L d n lam hn hLang W i j hij
  have hproper : N ⊓ BB < N := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have htop : M = ⊤ := by
      apply top_unique
      intro u _
      have hu : sp u ∈ N ⊓ BB := by rw [heq]; exact ⟨u, rfl⟩
      have hpre : u ∈ (BB).comap sp := hu.2
      rw [SourceLinearOrbitRegularIntersectionR8.B_special_preimage
        F L p d n lam hn hLang b k c hc b k c hc chi] at hpre
      exact hpre
    exact hProperOriginal.ne htop
  have himage : (N ⊔ BB).map act = SelectorStabilizerGeometryR2.automorphisms chi := by
    rw [← (sel).upper_cover]
    exact (sel).full_image
  have hjoined : ∃ Q : CyclotomicMatchedPairRealization (SpecialLinearGroup (Fin n) F)
      chi.realization (SelectorStabilizerGeometryR2.automorphisms chi),
      Q.pair.alpha.field = (beta).field ∧
      ∀ g : SpecialLinearGroup (Fin n) F,
        (Q.normalEquiv.symm g : Q.ambient) ∈ Q.lower ↔ (ee g : Ext) ∈ BB := by
    rw [← himage]
    exact matched_from_original_contraction
      (Fact.out : p.Prime) C hInt Xfix ell N BB ee lower act hrange chi beta
      hCactual restricted hdiag hproper hfix hbeta (sel).fields (bdShift + rank) hcontract hBrauer
  obtain ⟨Q, hfield, hpreimage⟩ := hjoined
  refine ⟨Q, hfield, ?_⟩
  intro g
  rw [hpreimage]
  change g ∈ (BB).comap sp ↔ g ∈ M
  rw [SourceLinearOrbitRegularIntersectionR8.B_special_preimage
    F L p d n lam hn hLang b k c hc b k c hc chi]


end Feit.TypeALinearNoGraphMatchedR44
