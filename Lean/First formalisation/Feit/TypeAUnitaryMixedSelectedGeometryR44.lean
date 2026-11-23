import Feit.SourceOriginalProperLeviSeriesR8
import Feit.SourceUnitaryMixedRegularConclusionR8
import Feit.SourceMixedQuotientSchemeR8

/-! Same original unitary graph-present selection and actual nonsplit smaller
generator. Preparatory native reuse only: zero independent coverage credit.
The final caller must construct the fixed graph scalar and consume both
chosenData and chosenGenerator with the same quadratic embedding. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 10
namespace Feit.TypeAUnitaryMixedSelectedGeometryR44
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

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
variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀ x, weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val * x⁻¹) =
    weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceUnitarySimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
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
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "k0" => f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)

local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p

local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)

/-- SAME native chosen generators and lower character. -/
structure SelectedData where
  c1 : fixedTorus (inverseFrobenius F L) 1
  hc1 : ∀ x, weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    (c1.val * ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x) =
      weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x
  c2 : fixedTorus (inverseFrobenius F L) 1
  hc2 : ∀ x, weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    (c2.val * ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x) =
      weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x
  beta : Irr M
  in_series : pullbackIrr eM beta ∈ series p psi V D true s
  signed : ∀ g, chi (eN g) =
    (sign p psi V D * V.induction D (pullbackIrr eM beta).closureValue g : ℂ)
  fields : chi.field ≤ beta.field
  whole_fixed : ∀ x : (SourceUnitaryRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f)),
    Irr.automorphism (act x.val) chi = chi ↔ Irr.automorphism ((SourceUnitaryMixedRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq z hgraph psi V hCovariance hConjugacy hEquivariance false true k0 0 c1 c2 hc1 hc2) x) beta = beta
  full_image : (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f)).map act = SelectorStabilizerGeometryR2.automorphisms chi
  upper_cover : (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f)) = (StandardUnitaryRegularExtensionR8.special F K hquad n p).range ⊔ (SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f))
  lower_preimage : (SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang K hquad iK f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f)).comap (StandardUnitaryRegularExtensionR8.special F K hquad n p) = M

include hE2 hrho hEval hColumn hNat hCycles hOddCycles hGrove hclosed hp hchar hSigned hGalois
  hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient
  hKL hPerfect hSimple hn3 hq hgraphE in
noncomputable def chosenData (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho) :
    SelectedData («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
      («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := z) («hgraph» := hgraph) («psi» := psi) («V» := V)
      («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
      («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) := by
  apply Classical.choice
  have hs := SourceOriginalProperLeviSeriesR8.unitary_mixed h hb hJordan F L K hquad iK hGrove p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles hOddCycles chi hchi z hgraph
  have hex := SourceUnitaryMixedRegularConclusionR8.exists_extension F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
    hLang K hquad iK z hgraph psi V hSigned hGalois hCovariance hPartition hConjugacy hEquivariance
    hNormalizer hLift hAmbient hKL hn3 f hq chi hgraphE hs
  obtain ⟨c1, hc1, c2, hc2, beta, hb⟩ := hex
  exact ⟨{
    c1 := c1, hc1 := hc1, c2 := c2, hc2 := hc2, beta := beta
    in_series := hb.1.1
    signed := hb.1.2.1
    fields := hb.1.2.2.1
    whole_fixed := hb.1.2.2.2.2.2.1
    full_image := hb.2.1
    upper_cover := by
      have hh := hb.1.2.2.2.2.2.2.2
      rw [hb.1.2.2.2.2.2.2.1] at hh
      exact hh
    lower_preimage := hb.2.2.1 }⟩


variable (sel : SelectedData («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := z) («hgraph» := hgraph) («psi» := psi) («V» := V)
  («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE))
local notation "c1" => sel.c1
local notation "hc1" => sel.hc1
local notation "c2" => sel.c2
local notation "hc2" => sel.hc2
local notation "a" => SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang K hquad iK f
local notation "t" => SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi a t
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W
local notation "Q" => SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f z hgraph k0 c1 hc1 c2 hc2 chi
local notation "J1" => SourceUnitaryMixedRegularFieldImageR8.B1 F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f z hgraph k0 c1 hc1 c2 hc2 chi
local notation "H" => (J1).subgroupOf BB
local instance selectedNormal : (H).Normal :=
  SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang
    K hquad iK f hq z hgraph k0 c1 hc1 c2 hc2 chi
local notation "r" => Nat.card Q
local notation "m" => r - 1
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action («F» := F) («L» := L) («p» := p) («d» := (FiniteTorusDualLabelsR3.commonLevel n)) («n» := n) («lam» := lam)
  («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («z» := z) («hgraph» := hgraph) («chi» := chi)
  («k» := k0) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2) («f» := f) («hq» := hq)
local notation "psiOf" => StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p iK
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1

/-- The same actual smaller stabilizer generator with its nonsplit power. -/
structure GeneratorData where
  x : BB
  l : LL
  b : Bool
  mixed_word : x.val = StandardUnitaryRegularExtensionR8.regular F K hquad n p l.val *
    t ^ (if b then 1 else 0 : ℕ) * a ^ (r0 / r)
  word : x.val = StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f / r)
  positive_step : 0 < f / r
  step_period : (f / r) * r = f
  order : orderOf (QuotientGroup.mk' H x) = m + 1
  generates : Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤
  power : (End.of (psiOf x.val.left b (f / r))) ^ (m + 1) =
    Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom

include hq hKL hPerfect hSimple hn3 hgraphE in
noncomputable def chosenGenerator : GeneratorData («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («K» := K) («hquad» := hquad) («iK» := iK) («z» := z) («hgraph» := hgraph) («psi» := psi) («V» := V)
  («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («f» := f) («hq» := hq) («chi» := chi) («hgraphE» := hgraphE) («sel» := sel) := by
  apply Classical.choice
  have hex := SourceMixedQuotientSchemeR8.Unitary.exists_actual_quotient_data («F» := F) («L» := L) («p» := p) («d» := (FiniteTorusDualLabelsR3.commonLevel n)) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («K» := K) («hquad» := hquad) («e» := iK) («z» := z) («hgraph» := hgraph) («chi» := chi) («k» := k0) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) («hgraphE» := hgraphE) rfl
  obtain ⟨x, l, b, hx⟩ := hex
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  have hm : m + 1 = r := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (show 0 < r from Nat.card_pos)))
  exact ⟨{
    x := x, l := l, b := b
    mixed_word := hx.1
    word := hx.2.1
    positive_step := hx.2.2.1
    step_period := hx.2.2.2.1
    order := by simpa only [hm] using hx.2.2.2.2.1
    generates := hx.2.2.2.2.2.1
    power := by simpa only [hm] using hx.2.2.2.2.2.2.1 }⟩

end Feit.TypeAUnitaryMixedSelectedGeometryR44
