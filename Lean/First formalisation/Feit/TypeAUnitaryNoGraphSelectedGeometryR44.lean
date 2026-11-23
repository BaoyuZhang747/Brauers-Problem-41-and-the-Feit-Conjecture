import Feit.SourceUnitaryPublishedOrbitRegularConclusionR8
import Feit.SourceNoGraphRegularGeneratorsR36
import Feit.SourceNoGraphFiberDataR36
import Feit.TypeARegularRightOrderR36

/-! One same-witness original unitary no-pure-graph context. Native original
selection and actual Lang/fibre constructors are reused without assuming their
outputs. This preparatory record packaging receives no new coverage credit.
The odd period and the graph-field generator remain the unitary ones. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxErrors 10
namespace Feit.TypeAUnitaryNoGraphSelectedGeometryR44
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
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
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

/-- Native selected original unitary data; the generator is the same odd-period graph-field word. -/
structure SelectedData where
  c : fixedTorus (inverseFrobenius F L) 1
  hc : ∀ x, weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p k0) x) =
      weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x
  beta : Irr M
  fieldStep_pos : 0 < k0
  field_period : k0 * r0 = f
  odd_period : Odd r0
  outer_generator : StandardUnitaryStabilizerImageR7.image F K hquad n chi = Subgroup.zpowers
    (SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) *
      StandardUnitaryCyclicOuterR7.frobeniusClass F K hquad n p ^ k0)
  full_image : (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f)).map act = SelectorStabilizerGeometryR2.automorphisms chi
  in_series : pullbackIrr eM beta ∈ series p psi V D true s
  signed : ∀ g, chi (eN g) = (sign p psi V D * V.induction D (pullbackIrr eM beta).closureValue g : ℂ)
  fields : chi.field ≤ beta.field
  unique : ∀ gamma : Irr M, pullbackIrr eM gamma ∈ series p psi V D true s →
    (∀ g, chi (eN g) = (sign p psi V D * V.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) → gamma = beta
  whole_fixed : ∀ x : (SourceUnitaryRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f)), Irr.automorphism (act x.val) chi = chi ↔ Irr.automorphism ((SourceUnitaryOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq psi V hCovariance hConjugacy hEquivariance true true k0 k0 c c hc hc) x) beta = beta
  beta_stabilizer : RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M (SourceUnitaryRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f)) (SourceUnitaryOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq psi V hCovariance hConjugacy hEquivariance true true k0 k0 c c hc hc) beta = SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f)
  upper_cover : SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f) = (StandardUnitaryRegularExtensionR8.special F K hquad n p).range ⊔ SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true k0 c hc hLang K hquad iK f)

include hE2 hrho hEval hColumn hNat hCycles hOddCycles hclosed hp hchar hSigned hGalois
  hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient
  hKL hPerfect hSimple hn3 hq hno in
noncomputable def chosenData (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho) :
    SelectedData (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn)
      (hLang := hLang) (K := K) (hquad := hquad) (iK := iK) (psi := psi) (V := V)
      (hCovariance := hCovariance) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance)
      (f := f) (hq := hq) (chi := chi) := Classical.choice (by
  have hs := SourceOriginalProperLeviSeriesR8.unitary_orbit h hb hJordan F L K hquad iK hGrove p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles hOddCycles chi hchi
  obtain ⟨b, c, hc, rfl, hodd, hpos, hperiod, hgen, hfull⟩ :=
    SourceNoGraphRegularGeneratorsR36.Unitary.exists_generators_with_arithmetic
      F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK psi V
        hEquivariance hPartition hAmbient hKL hn3 f hq chi hno hs
  obtain ⟨beta, hbeta⟩ := SourceUnitaryOrbitRegularSelectionR8.exists_beta_whole
    F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK psi V
      hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift
      f hq true true k0 k0 c c hc hc chi hs
  exact ⟨{
    c := c, hc := hc, beta := beta, fieldStep_pos := hpos, field_period := hperiod,
    odd_period := hodd, outer_generator := hgen, full_image := hfull,
    in_series := hbeta.1, signed := hbeta.2.1, fields := hbeta.2.2.1,
    unique := hbeta.2.2.2.1, whole_fixed := hbeta.2.2.2.2.2.1,
    beta_stabilizer := hbeta.2.2.2.2.2.2.1,
    upper_cover := by rw [hbeta.2.2.2.2.2.2.2, hbeta.2.2.2.2.2.2.1] }⟩)

section Fiber

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 HomogeneousSkewFiberSchemeIdentitiesR8
open CyclicQuotientActionExtension GroupSchemeFixedPointActionR8

variable (sel : SelectedData (F := F) (L := L) (p := p) (n := n)
  (lam := lam) (hn := hn) (hLang := hLang) (K := K) (hquad := hquad) (iK := iK) (psi := psi) (V := V)
  (hCovariance := hCovariance) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (f := f) (hq := hq) (chi := chi))
local notation "d" => FiniteTorusDualLabelsR3.commonLevel n
local notation "b" => true
local notation "c" => sel.c
local notation "hc" => sel.hc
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
local notation "q" => StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k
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
local notation "eta" => SourceMixedFiberCoordinatesR8.Unitary.embedding
  (F := F) (K := K) (L := L) (hquad := hquad) (e := iK) (n := n) (p := p) (f := f) (hq := hq)

/-- A normality proof already constructed for the literal regular supplement.
Proof irrelevance identifies it with the proof returned by the same-word data. -/
local instance regularNormal : (H).Normal := Classical.choose
  (SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data
    F L d n lam hn hLang K hquad iK p f hq b k c hc (1 : M))

theorem period_pos : 0 < r0 := Nat.card_pos

include hKL hPerfect hSimple hn3 hq sel in
theorem selected_right_order : orderOf q = r + 1 := by
  have hgen : StandardUnitaryStabilizerImageR7.image F K hquad n chi =
      Subgroup.zpowers (SourceUnitaryActionOuterR7.projection F K hquad n (act old)) := by
    simpa only [SourceUnitaryRegularSourceWordR8.sourceWord,
      StandardUnitaryRegularWordR8.projection_word F K hquad n p
        (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad iK) f hq,
      if_true, pow_one, StandardUnitaryNoGraphArithmeticR7.projection_primeWord] using sel.outer_generator
  have ho := TypeARegularRightOrderR36.unitary_right_order F K hquad n p hKL hn3 chi old hgen
  change orderOf q = r0 at ho
  exact ho.trans (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (period_pos (F := F) (K := K) (hquad := hquad) (n := n) (chi := chi))))).symm

/-- The literal original corrected action, chosen once after the original
series character and regular generator. All geometric equations are outputs. -/
structure FiberCore where
  l : M
  langPoint : base L ⟶ (G).X
  hNH : (N).subgroupOf B0 ≤ H
  hC : Z ≤ B0
  hCH : (Z).subgroupOf B0 ≤ H
  x : (B0 : Subgroup Ext)
  word : x.val = StandardUnitaryRegularWordR8.word F K hquad n p
    (toGU F K hquad n (l.val * y0)) f 1 k
  order : orderOf (QuotientGroup.mk' H x) = r + 1
  generates : Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤
  power_one : powerElement H x = 1

structure FiberAction extends FiberCore (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn)
    (hLang := hLang) (K := K) (hquad := hquad) (iK := iK) (psi := psi) (V := V)
    (hCovariance := hCovariance) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance)
    (f := f) (hq := hq) (chi := chi) sel where
  actor : H →* Aut G
  radical : H →* Aut UG
  restricts : ∀ v : H, inc ≫ (actor v).hom = (radical v).hom ≫ inc
  covariance : ∀ v : H, (actor v).hom ≫
    StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p iK
      (toGU F K hquad n (l.val * y0)) b k =
    StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p iK
      (toGU F K hquad n (l.val * y0)) b k ≫
        (actor (conjugationAction H x v)).hom
  fixed : ∀ z : N, eta z ≫ (FF).hom.hom = eta z
  power : (End.of (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p iK
      (toGU F K hquad n (l.val * y0)) b k)) ^ (r + 1) =
    FF ≫ (actor (powerElement H x)).hom
  points : ∀ (v : H) (z : N), eta z ≫ (actor v).hom.hom.hom =
    eta (SkewLeviFiberProduct.action N B0 v z)
  word_points : ∀ z : N, eta z ≫
    (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p iK
      (toGU F K hquad n (l.val * y0)) b k).hom.hom =
    eta (SkewLeviFiberProduct.action N B0 x z)

structure FiberData extends FiberAction (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn)
    (hLang := hLang) (K := K) (hquad := hquad) (iK := iK) (psi := psi) (V := V)
    (hCovariance := hCovariance) (hConjugacy := hConjugacy) (hEquivariance := hEquivariance)
    (f := f) (hq := hq) (chi := chi) sel where
  inner : ∀ m : (N ⊓ B0 : Subgroup Ext),
    (actor (intersectionIntoH N B0 H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate L G
        (eta (intersectionToN N B0 m)) (eta (intersectionToN N B0 m))
  scalar : ∀ m : (Z ⊓ B0 : Subgroup Ext),
    actor (intersectionIntoH Z B0 H hCH m) = 1
  lang_fixed : pointEnd L FF langPoint = langPoint
  lang_conjugate : (GroupSchemeImageNormalizerR8.innerHom L G langPoint).symm.conj sigma =
    End.of (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p iK
      (toGU F K hquad n (l.val * y0)) b k)

include hKL hPerfect hSimple hn3 in
noncomputable def chosenFiber
    (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
    (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L LH FH)
    (hDomainG : FiniteModelSteinbergR11.Domain Kmodel L G sigma) :
    FiberData (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn)
      (hLang := hLang) (K := K) (hquad := hquad) (iK := iK) (psi := psi) (V := V) (hCovariance := hCovariance)
      (hConjugacy := hConjugacy) (hEquivariance := hEquivariance)
      (f := f) (hq := hq) (chi := chi) sel :=
  Classical.choice (by
    have hperiod : r + 1 = r0 := Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt
        (period_pos (F := F) (K := K) (hquad := hquad) (n := n) (chi := chi))))
    obtain ⟨l, z, hNormal, hNH, hC, hCH, x, hx, ho, hg, hpe,
      actor, radical, hrestrict, hcov, hfixed, hpower, hpoints,
      hwordpoints, hinner, hscalar, hlang, hconj⟩ :=
      SourceNoGraphFiberDataR36.Unitary.exists_same_word_fiber_data
        F L d n lam hn hLang K hquad iK p f hq k c hc hKL hn3 r
        (by rw [hperiod]; exact sel.field_period)
        (by rw [hperiod]; exact sel.odd_period)
        (selected_right_order (hKL := hKL) (hn3 := hn3) (sel := sel))
        Kmodel hGeneralLang hDomainH hDomainG
    exact ⟨{
      l := l, langPoint := z, hNH := hNH, hC := hC, hCH := hCH,
      x := x, word := hx, order := ho, generates := hg, power_one := hpe,
      actor := actor, radical := radical, restricts := hrestrict,
      covariance := hcov, fixed := hfixed, power := hpower, points := hpoints,
      word_points := hwordpoints, inner := hinner, scalar := hscalar,
      lang_fixed := hlang, lang_conjugate := hconj }⟩)

end Fiber

end Feit.TypeAUnitaryNoGraphSelectedGeometryR44
