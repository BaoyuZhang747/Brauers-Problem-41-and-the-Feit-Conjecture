import Feit.SourceOriginalProperLeviSeriesR8
import Feit.SourceLinearMixedRegularConclusionR8
import Feit.SourceMixedQuotientSchemeR8

/-! Same original linear graph-present series character, selected lower character,
regular generators and exact nonsplit quotient data. This is preparatory native
reuse for the original Case 2 consumer; it has zero independent coverage credit.
The graph scalar coordinate z is explicit here; the original graph correction
must supply it before the final original caller can claim the full branch. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 10
namespace Feit.TypeALinearMixedSelectedGeometryR44

private theorem rank_three {n : ℕ} (hn3 : 3 ≤ n) : 3 ≤ Fintype.card (Fin n) := by
  simpa using hn3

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
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀ x, weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val * x⁻¹) =
    weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceLinearSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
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
  (hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (rank_three hn3) chi)

local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "act" => StandardLinearRegularExtensionR8.action F n p


local notation "r0" => Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (rank_three hn3) chi)


run_cmd Lean.logInfo "R44 linear mixed: section elaborated"

/-- SAME native chosen generators and lower character. -/
structure SelectedCore where
  c1 : fixedTorus (scalarFrobenius F L) 1
  hc1 : ∀ x, weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    (c1.val * ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x) =
      weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x
  c2 : fixedTorus (scalarFrobenius F L) 1
  hc2 : ∀ x, weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    (c2.val * ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x) =
      weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x
  beta : Irr M

run_cmd Lean.logInfo "R44 linear mixed: selection core elaborated"

structure SelectedSeries extends SelectedCore («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
    («hLang» := hLang) («z» := z) («hgraph» := hgraph) («hKL» := hKL) («hn3» := hn3) («f» := f) («chi» := chi) where
  in_series : pullbackIrr eM beta ∈ series p psi V D true s
  signed : ∀ g, chi (eN g) =
    (sign p psi V D * V.induction D (pullbackIrr eM beta).closureValue g : ℂ)
  fields : chi.field ≤ beta.field

run_cmd Lean.logInfo "R44 linear mixed: series fields elaborated"

structure SelectedData extends SelectedSeries («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
    («hLang» := hLang) («z» := z) («hgraph» := hgraph) («psi» := psi) («V» := V)
    («hKL» := hKL) («hn3» := hn3) («f» := f) («chi» := chi) where
  whole_fixed : ∀ x : (SourceLinearRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang)),
    Irr.automorphism (act x.val) chi = chi ↔ Irr.automorphism ((SourceLinearMixedRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z hgraph psi V hCovariance hConjugacy hEquivariance false true k0 0 c1 c2 hc1 hc2) x) beta = beta
  full_image : (SourceLinearRegularCharacterCoverR8.A F n p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang)).map act = SelectorStabilizerGeometryR2.automorphisms chi
  upper_cover : (SourceLinearRegularCharacterCoverR8.A F n p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang)) = (StandardLinearRegularExtensionR8.special F n p).range ⊔ (SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang))
  lower_preimage : (SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang)).comap (StandardLinearRegularExtensionR8.special F n p) = M

run_cmd Lean.logInfo "R44 linear mixed: selected data elaborated"

include hE2 hrho hEval hColumn hNat hCycles hclosed hp hchar hSigned hGalois
  hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient
  hKL hPerfect hSimple hn3 hq hgraphE in
noncomputable def chosenData (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho) :
    SelectedData («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
      («hLang» := hLang) («z» := z) («hgraph» := hgraph) («psi» := psi) («V» := V)
      («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
      («hKL» := hKL) («hn3» := hn3) («f» := f) («chi» := chi) := by
  apply Classical.choice
  have hs := SourceOriginalProperLeviSeriesR8.linear_mixed h hb hJordan F L p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles chi hchi z hgraph
  have hex := SourceLinearMixedRegularConclusionR8.exists_extension F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
    hLang z hgraph psi V hSigned hGalois hCovariance hPartition hConjugacy hEquivariance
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


run_cmd Lean.logInfo "R44 linear mixed: chosenData elaborated"

variable (sel : SelectedData («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («z» := z) («hgraph» := hgraph) («psi» := psi) («V» := V)
  («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («chi» := chi))
local notation "c1" => sel.c1
local notation "hc1" => sel.hc1
local notation "c2" => sel.c2
local notation "hc2" => sel.hc2
local notation "a" => SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang
local notation "t" => SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi a t
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W
local notation "Q" => SourceLinearMixedRegularFieldImageR8.fieldImage F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z hgraph k0 c1 hc1 c2 hc2 chi
local notation "J1" => SourceLinearMixedRegularFieldImageR8.B1 F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z hgraph k0 c1 hc1 c2 hc2 chi
local notation "H" => (J1).subgroupOf BB
local instance selectedNormal : (H).Normal :=
  SourceLinearMixedRegularFieldQuotientR8.B1_normal F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang
    z hgraph k0 c1 hc1 c2 hc2 chi
local notation "r" => Nat.card Q
local notation "m" => r - 1
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action («F» := F) («L» := L) («p» := p) («d» := (FiniteTorusDualLabelsR3.commonLevel n)) («n» := n) («lam» := lam)
  («hn» := hn) («hLang» := hLang) («z» := z) («hgraph» := hgraph) («chi» := chi)
  («k» := k0) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2)
local notation "psiOf" => StandardRegularPrimeSchemeR8.Linear.morphism F L n p
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1

/-- The same actual smaller stabilizer generator with its nonsplit power. -/
structure GeneratorData where
  x : BB
  l : LL
  b : Bool
  mixed_word : x.val = StandardLinearRegularExtensionR8.regular F n p l.val *
    t ^ (if b then 1 else 0 : ℕ) * a ^ (r0 / r)
  word : x.val = StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f / r)
  positive_step : 0 < f / r
  step_period : (f / r) * r = f

  order : orderOf (QuotientGroup.mk' H x) = m + 1
  generates : Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤
  power : (End.of (psiOf x.val.left b (f / r))) ^ (m + 1) =
    Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom

run_cmd Lean.logInfo "R44 linear mixed: generator data elaborated"

include hq in
noncomputable def chosenGenerator : GeneratorData («F» := F) («L» := L) («p» := p) («n» := n) («lam» := lam) («hn» := hn)
  («hLang» := hLang) («z» := z) («hgraph» := hgraph) («psi» := psi) («V» := V)
  («hCovariance» := hCovariance) («hConjugacy» := hConjugacy) («hEquivariance» := hEquivariance)
  («hKL» := hKL) («hn3» := hn3) («f» := f) («chi» := chi) («sel» := sel) := by
  apply Classical.choice
  have hex := SourceMixedQuotientSchemeR8.Linear.exists_actual_quotient_data («F» := F) («L» := L) («p» := p) («d» := (FiniteTorusDualLabelsR3.commonLevel n)) («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («z» := z) («hgraph» := hgraph) («chi» := chi) («k» := k0) («c1» := c1) («hc1» := hc1) («c2» := c2) («hc2» := hc2) («hKL» := hKL) («hn3» := hn3) («f» := f) («hq» := hq) rfl
  obtain ⟨x, l, b, hx⟩ := hex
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

run_cmd Lean.logInfo "R44 linear mixed: chosenGenerator elaborated"

end Feit.TypeALinearMixedSelectedGeometryR44
