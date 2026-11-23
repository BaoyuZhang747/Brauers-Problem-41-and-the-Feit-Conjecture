import Feit.SourceLinearPublishedOrbitRegularConclusionR8
import Feit.SourceNoGraphRegularGeneratorsR36
import Feit.SourceNoGraphFiberDataR36
import Feit.TypeARegularRightOrderR36

/-!
# One selected original linear no-graph context

Plain source for the same-witness input to the pending matched-pair endpoint.
This packages existing native selection and generator outputs; it is not new
mathematical coverage and does not by itself settle the proper-Levi case.
The original published rho and same constituent chi enter once. Their series
membership, generator, scalar correction and lower beta are constructed using
existing genuine theorems. No diagnostic compatibility module is imported.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.TypeALinearNoGraphSelectedGeometryR44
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

/-- Native selected objects and their literal original compatibility data. -/
structure SelectedData where
  b : Bool
  c : fixedTorus (scalarFrobenius F L) 1
  hc : ∀ x, weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k0) x) =
      weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x
  beta : Irr M
  fieldStep_pos : 0 < k0
  field_period : k0 * r0 = f
  parity : Even ((if b then 1 else 0 : ℕ) * r0)
  outer_generator : StandardLinearStabilizerImageR7.image F (Fin n) chi = Subgroup.zpowers
    (StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ^ (if b then 1 else 0 : ℕ) *
      StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p) ^ k0)
  full_image : (SourceLinearRegularCharacterCoverR8.A F n p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang)).map act = SelectorStabilizerGeometryR2.automorphisms chi
  in_series : pullbackIrr eM beta ∈ series p psi V D true s
  signed : ∀ g, chi (eN g) =
    (sign p psi V D * V.induction D (pullbackIrr eM beta).closureValue g : ℂ)
  fields : chi.field ≤ beta.field
  unique : ∀ gamma : Irr M, pullbackIrr eM gamma ∈ series p psi V D true s →
    (∀ g, chi (eN g) =
      (sign p psi V D * V.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) → gamma = beta
  whole_fixed : ∀ x : SourceLinearRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang),
    Irr.automorphism (act x.val) chi = chi ↔ Irr.automorphism ((SourceLinearOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang psi V hCovariance hConjugacy hEquivariance b b k0 k0 c c hc hc) x) beta = beta
  beta_stabilizer : RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M
    (SourceLinearRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang)) (SourceLinearOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang psi V hCovariance hConjugacy hEquivariance b b k0 k0 c c hc hc) beta = SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang)
  upper_cover : SourceLinearRegularCharacterCoverR8.A F n p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang) = (StandardLinearRegularExtensionR8.special F n p).range ⊔ SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang)

include hE2 hrho hEval hColumn hNat hCycles hclosed hp hchar hSigned hGalois
  hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient
  hKL hPerfect hSimple hn3 hq hno in
noncomputable def chosenData (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho) :
    SelectedData (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn)
      (hLang := hLang) (psi := psi) (V := V) (hCovariance := hCovariance)
      (hConjugacy := hConjugacy) (hEquivariance := hEquivariance) (f := f) (chi := chi) := by
  have hs := SourceOriginalProperLeviSeriesR8.linear_orbit h hb hJordan F L p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles chi hchi
  have hg := SourceNoGraphRegularGeneratorsR36.Linear.exists_generators_with_arithmetic
    F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang psi V
      hEquivariance hPartition hAmbient hKL hn3 f hq chi hno hs
  let b := Classical.choose hg
  let h1 := Classical.choose_spec hg
  let c := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let hc := Classical.choose h2
  have hroot := Classical.choose_spec h2
  have hb := SourceLinearOrbitRegularSelectionR8.exists_beta_whole
    F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang psi V
      hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift
      b b k0 k0 c c hc hc chi hs
  let beta := Classical.choose hb
  have hbeta := Classical.choose_spec hb
  exact {
    b := b
    c := c
    hc := hc
    beta := beta
    fieldStep_pos := hroot.1
    field_period := hroot.2.1
    parity := hroot.2.2.1
    outer_generator := hroot.2.2.2.1
    full_image := hroot.2.2.2.2
    in_series := hbeta.1
    signed := hbeta.2.1
    fields := hbeta.2.2.1
    unique := hbeta.2.2.2.1
    whole_fixed := hbeta.2.2.2.2.2.1
    beta_stabilizer := hbeta.2.2.2.2.2.2.1
    upper_cover := by
      rw [hbeta.2.2.2.2.2.2.2, hbeta.2.2.2.2.2.2.1] }


section Fiber

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 HomogeneousSkewFiberSchemeIdentitiesR8
open CyclicQuotientActionExtension GroupSchemeFixedPointActionR8

variable (sel : SelectedData (F := F) (L := L) (p := p) (n := n)
  (lam := lam) (hn := hn) (hLang := hLang) (psi := psi) (V := V)
  (hCovariance := hCovariance) (hConjugacy := hConjugacy)
  (hEquivariance := hEquivariance) (f := f) (chi := chi))
local notation "d" => FiniteTorusDualLabelsR3.commonLevel n
local notation "b" => sel.b
local notation "c" => sel.c
local notation "hc" => sel.hc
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
local notation "q" => StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k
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
local notation "eta" => SourceMixedFiberCoordinatesR8.Linear.embedding
  (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)

/-- A normality proof already constructed for the literal regular supplement.
Proof irrelevance identifies it with the proof returned by the same-word data. -/
local instance regularNormal : (H).Normal := Classical.choose
  (SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data
    F L d n lam hn hLang p b k c hc (1 : M))

theorem period_pos : 0 < r0 := Nat.card_pos

include hKL hPerfect hSimple hn3 in
theorem selected_right_order : orderOf q = r + 1 := by
  have hgen : StandardLinearStabilizerImageR7.image F (Fin n) chi =
      Subgroup.zpowers (StandardLinearStabilizerImageR7.projection F (Fin n)
        (act old)) := by
    simpa only [SourceLinearRegularSourceWordR8.sourceWord,
      StandardLinearRegularWordR8.projection_word] using sel.outer_generator
  have ho := TypeARegularRightOrderR36.linear_right_order F n p hKL hn3 chi old hgen
  change orderOf q = r0 at ho
  exact ho.trans (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (period_pos (F := F) (n := n) (chi := chi))))).symm

/-- The literal original corrected action, chosen once after the original
series character and regular generator. All geometric equations are outputs. -/
structure FiberData where
  l : M
  langPoint : base L ⟶ (G).X
  hNH : (N).subgroupOf B0 ≤ H
  hC : Z ≤ B0
  hCH : (Z).subgroupOf B0 ≤ H
  x : (B0 : Subgroup Ext)
  word : x.val = StandardLinearRegularWordR8.word F n p
    (SpecialLinearGroup.toGL (l.val * y0)) (if b then 1 else 0) k
  order : orderOf (QuotientGroup.mk' H x) = r + 1
  generates : Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤
  power_one : powerElement H x = 1
  actor : H →* Aut G
  radical : H →* Aut UG
  restricts : ∀ v : H, inc ≫ (actor v).hom = (radical v).hom ≫ inc
  covariance : ∀ v : H, (actor v).hom ≫
    StandardRegularPrimeSchemeR8.Linear.morphism F L n p
      (SpecialLinearGroup.toGL (l.val * y0)) b k =
    StandardRegularPrimeSchemeR8.Linear.morphism F L n p
      (SpecialLinearGroup.toGL (l.val * y0)) b k ≫
        (actor (conjugationAction H x v)).hom
  fixed : ∀ z : N, eta z ≫ (FF).hom.hom = eta z
  power : (End.of (StandardRegularPrimeSchemeR8.Linear.morphism F L n p
      (SpecialLinearGroup.toGL (l.val * y0)) b k)) ^ (r + 1) =
    FF ≫ (actor (powerElement H x)).hom
  points : ∀ (v : H) (z : N), eta z ≫ (actor v).hom.hom.hom =
    eta (SkewLeviFiberProduct.action N B0 v z)
  word_points : ∀ z : N, eta z ≫
    (StandardRegularPrimeSchemeR8.Linear.morphism F L n p
      (SpecialLinearGroup.toGL (l.val * y0)) b k).hom.hom =
    eta (SkewLeviFiberProduct.action N B0 x z)
  inner : ∀ m : (N ⊓ B0 : Subgroup Ext),
    (actor (intersectionIntoH N B0 H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate L G
        (eta (intersectionToN N B0 m)) (eta (intersectionToN N B0 m))
  scalar : ∀ m : (Z ⊓ B0 : Subgroup Ext),
    actor (intersectionIntoH Z B0 H hCH m) = 1
  lang_fixed : pointEnd L FF langPoint = langPoint
  lang_conjugate : (GroupSchemeImageNormalizerR8.innerHom L G langPoint).symm.conj sigma =
    End.of (StandardRegularPrimeSchemeR8.Linear.morphism F L n p
      (SpecialLinearGroup.toGL (l.val * y0)) b k)

include hKL hPerfect hSimple hn3 in
noncomputable def chosenFiber
    (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
    (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L LH FH)
    (hDomainG : FiniteModelSteinbergR11.Domain Kmodel L G sigma) :
    FiberData (F := F) (L := L) (p := p) (n := n) (lam := lam) (hn := hn)
      (hLang := hLang) (psi := psi) (V := V) (hCovariance := hCovariance)
      (hConjugacy := hConjugacy) (hEquivariance := hEquivariance)
      (f := f) (hq := hq) (chi := chi) sel :=
  Classical.choice (by
    have hperiod : r + 1 = r0 := Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt
        (period_pos (F := F) (n := n) (chi := chi))))
    obtain ⟨l, z, hNormal, hNH, hC, hCH, x, hx, ho, hg, hpe,
      actor, radical, hrestrict, hcov, hfixed, hpower, hpoints,
      hwordpoints, hinner, hscalar, hlang, hconj⟩ :=
      SourceNoGraphFiberDataR36.Linear.exists_same_word_fiber_data
        F L d n lam hn hLang p b k c hc f hq hKL hn3 r
        (by rw [hperiod]; exact sel.field_period)
        (by rw [hperiod]; exact sel.parity)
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

end Feit.TypeALinearNoGraphSelectedGeometryR44
