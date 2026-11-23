import Feit.SourceNoGraphFiberDataR36
import Feit.SourceLinearRegularCentralizerR8
import Feit.SourceUnitaryRegularCentralizerR8

/-! The literal original no-graph constant carrier and its full action are
restricted to the upper-character stabilizer by inclusion of fibre pairs.
The original SL/SU and rational-Levi coordinates retain the same corrected
word and quotient models. Normal translation and full-centralizer triviality
are derived from the native data, not supplied as geometric conclusions. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Matrix Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceNoGraphConstantActionR36
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 FiniteUnitaryEigenKernelProfilesR3
open FiniteFieldFixedMatricesR3 SpecialLinearInnerGraphSchemeR8
open AlgebraicSchemeActionR8 HomogeneousSkewFiberSchemeIdentitiesR8
open AlgebraicHomogeneousQuotientStatementR8 ConstantSkewSpecialLinearLangR8
open CyclicQuotientActionExtension
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

private def originalTranslation (L : Type) [Field L] (n r : ℕ)
    (psi : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)))
    (a b : base L ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)).X)
    (Z0 : Over (Spec (CommRingCat.of L)))
    (z : Z0 ⟶ (∏ᶜ ambientFactors L (Fin n) r).X) :
    Z0 ⟶ (∏ᶜ ambientFactors L (Fin n) r).X :=
  (baseMap L Z0 ≫ HomogeneousSkewLangTranslationR8.pointTuple L r
    (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)) psi a) * z *
      (baseMap L Z0 ≫ HomogeneousSkewLangTranslationR8.pointTuple L r
        (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)) psi b)⁻¹

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀ x, weight L (scalarFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x) =
      weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "old" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang
local notation "g0" => SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang
local notation "y0" => SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g0
local notation "B0" => (LL).map reg ⊔ Subgroup.closure ({old,old} : Set Ext)
local notation "H" => ((LL).map reg).subgroupOf B0
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0

variable (f : ℕ) (hq : Nat.card F = p ^ f)
local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1)
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "N" => (sp).range
local notation "Z" => VirtualDiagonalCentralizer.centralizer N
local instance specialNormal : (N).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp (StandardLinearRegularExtensionR8.action F n p) (StandardLinearRegularExtensionR8.special_conjugation F n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardLinearRegularExtensionR8.special_injective F n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "eta" => SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)
variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3 ≤ n)

variable (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi old old

def lowerEquiv : MM ≃* (N ⊓ BB : Subgroup Ext) :=
  (MulEquiv.subgroupCongr (SourceLinearOrbitRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang b k c hc b k c hc chi).symm).trans
    (EmbeddedNormalFiberCoordinatesR8.intersectionEquiv sp (StandardLinearRegularExtensionR8.special_injective F n p) BB)

local notation "lower" => lowerEquiv (F := F) (L := L) (d := d) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (p := p) (b := b) (k := k) (c := c) (hc := hc) (chi := chi)

theorem lower_to_normal (m : MM) :
    HomogeneousLangFiberProductActionR8.normalToN N BB (lower m) = ee m.val := by
  apply Subtype.ext
  rfl

def ambientInclusion : OddDualityFiberGeometryR2.Ambient N BB →*
    OddDualityFiberGeometryR2.Ambient N B0 where
  toFun z := ⟨(z.val.1, ⟨z.val.2.val, z.val.2.property.2⟩), z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "jB" => ambientInclusion (F := F) (L := L) (d := d) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (p := p) (b := b) (k := k) (c := c) (hc := hc) (chi := chi)
local notation "jM" => Subgroup.inclusion (inf_le_inf_left N (show BB ≤ B0 from inf_le_right))
local notation "ePair" => (ee).prodCongr lower

include hKL hPerfect hSimple hn3 in
theorem centralizer_le_stabilizer : Z ≤ BB := by
  rw [SourceMixedFiberCoordinatesR8.Linear.centralizer_eq_scalars (F := F) (n := n) (p := p) hKL hn3]
  exact SourceLinearRegularCentralizerR8.scalars_le_B F L d n lam hn hLang W p hKL hn3 chi old old

variable (l : (SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))) (r : ℕ) [hN : Subgroup.Normal ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))))]
  (x : ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) : Subgroup (StandardLinearRegularExtensionR8.Extension F n p))) (A : ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) →* Aut (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0))) (V : ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) →* Aut (SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm)))
local notation "g" => SpecialLinearGroup.toGL (l.val * y0)
local notation "Y" => unitEmbedding (algebraMap F L) g
local notation "psi" => correctedWord L (Fin n) p k b 1 Y
variable (hs : ∀ v : ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))), (SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)) ≫ (A v).hom = (V v).hom ≫ (SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)))
  (ho : orderOf (QuotientGroup.mk' ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) x) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) x) = ⊤)
  (hpsi : ∀ v : ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))), (A v).hom ≫ (correctedWord L (Fin n) p k b 1 (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (l.val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang)))))) = (correctedWord L (Fin n) p k b 1 (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (l.val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang)))))) ≫ (A (conjugationAction ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) x v)).hom)
  (hF : ∀ z : (((StandardLinearRegularExtensionR8.special F n p)).range), (SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) z ≫ ((End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1))).hom.hom = (SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) z)
  (hpower : ((End.of (correctedWord L (Fin n) p k b 1 (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (l.val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang))))))) ^ (r + 1) : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0))) = (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1)) ≫ (A (powerElement ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) x)).hom)
  (hK : ∀ (v : ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))))) (z : (((StandardLinearRegularExtensionR8.special F n p)).range)), (SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) z ≫ (A v).hom.hom.hom =
    (SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) (SkewLeviFiberProduct.action (((StandardLinearRegularExtensionR8.special F n p)).range) (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) v z))
  (ha : ∀ z : (((StandardLinearRegularExtensionR8.special F n p)).range), (SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) z ≫ (correctedWord L (Fin n) p k b 1 (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (l.val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang)))))).hom.hom = (SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) (SkewLeviFiberProduct.action (((StandardLinearRegularExtensionR8.special F n p)).range) (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) x z))
  (hNH : ((((StandardLinearRegularExtensionR8.special F n p)).range)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) ≤ ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))))
  (hi : ∀ m : ((((StandardLinearRegularExtensionR8.special F n p)).range) ⊓ (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) : Subgroup (StandardLinearRegularExtensionR8.Extension F n p)),
    (A (intersectionIntoH (((StandardLinearRegularExtensionR8.special F n p)).range) (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0))
        ((SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) (intersectionToN (((StandardLinearRegularExtensionR8.special F n p)).range) (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) m)) ((SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)) (intersectionToN (((StandardLinearRegularExtensionR8.special F n p)).range) (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) m)))
  (hC : (VirtualDiagonalCentralizer.centralizer (((StandardLinearRegularExtensionR8.special F n p)).range)) ≤ (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) (hCH : ((VirtualDiagonalCentralizer.centralizer (((StandardLinearRegularExtensionR8.special F n p)).range))).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) ≤ ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))))
  (hzero : ∀ m : ((VirtualDiagonalCentralizer.centralizer (((StandardLinearRegularExtensionR8.special F n p)).range)) ⊓ (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) : Subgroup (StandardLinearRegularExtensionR8.Extension F n p)), A (intersectionIntoH (VirtualDiagonalCentralizer.centralizer (((StandardLinearRegularExtensionR8.special F n p)).range)) (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p))) ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) hCH m) = 1)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
local notation "tail" => A (powerElement H x)
variable (Qc : QuotientData L (∏ᶜ ambientFactors L (Fin n) r)
    (∏ᶜ radicalFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) b 1 r)
    (constantInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) k b 1 (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (l.val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang))))) (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) r))
  (Tc : QuotientData L (∏ᶜ ambientFactors L (Fin n) r)
    (∏ᶜ imageFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) b 1 r)
    (imageInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) k b 1 (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (l.val * (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang))))) (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) r (A (powerElement ((((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p)).subgroupOf (((SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam))).map (StandardLinearRegularExtensionR8.regular F n p) ⊔ Subgroup.closure ({(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang),(SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang)} : Set (StandardLinearRegularExtensionR8.Extension F n p)))) x))))

local notation "X" => locus L (Fin n) p WF k b 1 Y C0 r tail hQuotient Qc Tc
local notation "full" => ConstantSkewLangFiberActionR8.action L (Fin n) p WF k b 1 Y C0 r N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha
local notation "normal" => ConstantSkewLangFiberActionR8.normalAction L (Fin n) p WF k b 1 Y C0 r N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower ha hNH hi
local notation "restricted" => (full).comp jB
local notation "onOriginal" => (normal).comp (((MonoidHom.id N).prodMap jM).comp (ePair).toMonoidHom)
local notation "originalMap" => (OddDualityFiberGeometryR2.normalInclusion N BB).comp (ePair).toMonoidHom
local notation "tuple0" => HomogeneousSkewOriginalPointCovarianceR8.tuple L r G (End.of psi) eta0
local notation "PG" => (∏ᶜ ambientFactors L (Fin n) r)
local notation "Phi" => skewWord L (Fin n) p k b 1 Y r tail
local notation "step" => radicalStep L (Fin n) p WF k b 1 r
local notation "hstep" => radical_square L (Fin n) p WF k b 1 Y C0 r tail
local notation "orbit" => canonicalOrbit L (Fin n) p WF k b 1 Y C0 r tail hQuotient Qc Tc
local notation "toQ" => HomogeneousLangFiberR8.toQuotient L Qc Tc Phi step hstep orbit

def fullAction : OddDualityFiberGeometryR2.Ambient N B0 →* Aut X := full

def restrictedAction : OddDualityFiberGeometryR2.Ambient N BB →* Aut X := restricted

def originalNormal : (SpecialLinearGroup (Fin n) F) × MM →* Aut X := onOriginal

theorem original_normal_eq : onOriginal = (restricted).comp originalMap := by
  apply MonoidHom.ext
  intro z
  change normal (ee z.1, jM (lower z.2)) = full (jB
    (OddDualityFiberGeometryR2.normalInclusion N BB (ee z.1, lower z.2)))
  change normal (ee z.1, jM (lower z.2)) = full
    (OddDualityFiberGeometryR2.normalInclusion N B0 (ee z.1, jM (lower z.2)))
  exact (ConstantSkewLangFiberActionR8.normal_restriction L (Fin n) p WF k b 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hNH hi _).symm

include hKL hPerfect hSimple hn3 hC hCH hzero in
theorem diagonal_identity (z : Z) :
    restricted (VirtualDiagonalCentralizer.diagonalInclusion N BB
      (centralizer_le_stabilizer (F := F) (L := L) (d := d) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (p := p) (b := b) (k := k) (c := c) (hc := hc) (chi := chi) (hKL := hKL) (hn3 := hn3)) z) = 1 := by
  change full (VirtualDiagonalCentralizer.diagonalInclusion N B0 hC z) = 1
  exact ConstantSkewLangFiberActionR8.diagonal_identity L (Fin n) p WF k b 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hC hCH hzero z

include hNH hi in
theorem original_normal_on_lift (n0 : SpecialLinearGroup (Fin n) F) (m0 : MM)
    (Z0 : Over (Spec (CommRingCat.of L))) (y : Z0 ⟶ X) (z : Z0 ⟶ (PG).X)
    (hy : y ≫ toQ = z ≫ Qc.quotientMap) :
    (y ≫ (restricted (originalMap (n0,m0))).hom) ≫ toQ =
      originalTranslation L n r (End.of psi) (eta0 n0) (eta0 m0.val) Z0 z ≫ Qc.quotientMap := by
  have hh := ConstantSkewLangFiberActionR8.normal_on_lift L (Fin n) p WF k b 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hNH hi
      (ee n0) (jM (lower m0)) Z0 y z hy
  have hm : HomogeneousLangFiberProductActionR8.normalToN N B0 (jM (lower m0)) = ee m0.val := by
    apply Subtype.ext
    rfl
  have hnpoint : eta (ee n0) = eta0 n0 :=
    SourceMixedFiberCoordinatesR8.Linear.embedding_special (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq) n0
  have hmpoint : eta (HomogeneousLangFiberProductActionR8.normalToN N B0 (jM (lower m0))) =
      eta0 m0.val :=
    (congrArg eta hm).trans (SourceMixedFiberCoordinatesR8.Linear.embedding_special
      (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq) m0.val)
  exact hh.trans (congrArg₂
    (fun a b : base L ⟶ (G).X =>
      originalTranslation L n r (End.of psi) a b Z0 z ≫ Qc.quotientMap) hnpoint hmpoint)

variable (hAmbient : IsReduced (∏ᶜ ambientFactors L (Fin n) r).X.left)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
  (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport L p)
  (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)

include hNH hi in
theorem original_normal_trace (z : (SpecialLinearGroup (Fin n) F) × MM) :
    ClassicalCompactSupportInterfaceR8.eulerTrace C (geometry L (Fin n) p WF k b 1 Y C0 r tail hQuotient Qc Tc hAmbient hOrbit) ell onOriginal z =
      ClassicalCompactSupportInterfaceR8.eulerTrace C (geometry L (Fin n) p WF k b 1 Y C0 r tail hQuotient Qc Tc hAmbient hOrbit) ell restricted (originalMap z) := by
  have hh := ConstantSkewLangFiberActionR8.normal_restriction L (Fin n) p WF k b 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hNH hi
      (ee z.1, jM (lower z.2))
  have he : onOriginal z = restricted (originalMap z) := hh.symm
  exact congrArg (fun a : Aut X => ClassicalCompactSupportInterfaceR8.eulerTrace C
    (geometry L (Fin n) p WF k b 1 Y C0 r tail hQuotient Qc Tc hAmbient hOrbit) ell
      (MonoidHom.id (Aut X)) a) he

end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F = p^f)
  (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀ x, weight L (inverseFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p k) x) =
      weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "old" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f
local notation "g0" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e
local notation "y0" => SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g0
local notation "B0" => (LL).map reg ⊔ Subgroup.closure ({old,old} : Set Ext)
local notation "H" => ((LL).map reg).subgroupOf B0
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0

local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1)
local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "N" => (sp).range
local notation "Z" => VirtualDiagonalCentralizer.centralizer N
local instance specialNormal : (N).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp (StandardUnitaryRegularExtensionR8.action F K hquad n p) (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "eta" => SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)
variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3 ≤ n)

variable (chi : Irr (standardSU F K hquad n))
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi old old

def lowerEquiv : MM ≃* (N ⊓ BB : Subgroup Ext) :=
  (MulEquiv.subgroupCongr (SourceUnitaryOrbitRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang K hquad e f hq true k c hc true k c hc chi).symm).trans
    (EmbeddedNormalFiberCoordinatesR8.intersectionEquiv sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p) BB)

local notation "lower" => lowerEquiv (F := F) (L := L) (d := d) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (K := K) (hquad := hquad) (e := e) (p := p) (f := f) (k := k) (c := c) (hc := hc) (chi := chi) (hq := hq)

theorem lower_to_normal (m : MM) :
    HomogeneousLangFiberProductActionR8.normalToN N BB (lower m) = ee m.val := by
  apply Subtype.ext
  rfl

def ambientInclusion : OddDualityFiberGeometryR2.Ambient N BB →*
    OddDualityFiberGeometryR2.Ambient N B0 where
  toFun z := ⟨(z.val.1, ⟨z.val.2.val, z.val.2.property.2⟩), z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "jB" => ambientInclusion (F := F) (L := L) (d := d) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (K := K) (hquad := hquad) (e := e) (p := p) (f := f) (k := k) (c := c) (hc := hc) (chi := chi)
local notation "jM" => Subgroup.inclusion (inf_le_inf_left N (show BB ≤ B0 from inf_le_right))
local notation "ePair" => (ee).prodCongr lower

include hKL hPerfect hSimple hn3 in
theorem centralizer_le_stabilizer : Z ≤ BB := by
  rw [SourceMixedFiberCoordinatesR8.Unitary.centralizer_eq_scalars (F := F) (K := K) (hquad := hquad) (n := n) (p := p) hKL hn3]
  exact SourceUnitaryRegularCentralizerR8.scalars_le_B F L d n lam hn hLang K hquad e W p hKL hn3 chi old old

variable (l : (SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))) (r : ℕ) [hN : Subgroup.Normal ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))]
  (x : ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) : Subgroup (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) (A : ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) →* Aut (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0))) (V : ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) →* Aut (SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm)))
local notation "g" => toGU F K hquad n (l.val * y0)
local notation "Y" => unitEmbedding e.toRingHom (g).val
local notation "psi" => correctedWord L (Fin n) p k true 1 Y
variable (hs : ∀ v : ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))), (SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)) ≫ (A v).hom = (V v).hom ≫ (SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)))
  (ho : orderOf (QuotientGroup.mk' ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) x) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) x) = ⊤)
  (hpsi : ∀ v : ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))), (A v).hom ≫ (correctedWord L (Fin n) p k true 1 (unitEmbedding e.toRingHom ((toGU F K hquad n (l.val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e))))).val)) = (correctedWord L (Fin n) p k true 1 (unitEmbedding e.toRingHom ((toGU F K hquad n (l.val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e))))).val)) ≫ (A (conjugationAction ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) x v)).hom)
  (hF : ∀ z : (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range), (SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) z ≫ ((End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1))).hom.hom = (SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) z)
  (hpower : ((End.of (correctedWord L (Fin n) p k true 1 (unitEmbedding e.toRingHom ((toGU F K hquad n (l.val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e))))).val))) ^ (r + 1) : End (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0))) = (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1)) ≫ (A (powerElement ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) x)).hom)
  (hK : ∀ (v : ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) (z : (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range)), (SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) z ≫ (A v).hom.hom.hom =
    (SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) (SkewLeviFiberProduct.action (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range) (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) v z))
  (ha : ∀ z : (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range), (SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) z ≫ (correctedWord L (Fin n) p k true 1 (unitEmbedding e.toRingHom ((toGU F K hquad n (l.val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e))))).val)).hom.hom = (SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) (SkewLeviFiberProduct.action (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range) (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) x z))
  (hNH : ((((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ≤ ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))))
  (hi : ∀ m : ((((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range) ⊓ (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) : Subgroup (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)),
    (A (intersectionIntoH (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range) (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate L (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0))
        ((SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) (intersectionToN (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range) (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) m)) ((SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)) (intersectionToN (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range) (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) m)))
  (hC : (VirtualDiagonalCentralizer.centralizer (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range)) ≤ (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) (hCH : ((VirtualDiagonalCentralizer.centralizer (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range))).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ≤ ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))))
  (hzero : ∀ m : ((VirtualDiagonalCentralizer.centralizer (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range)) ⊓ (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) : Subgroup (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)), A (intersectionIntoH (VirtualDiagonalCentralizer.centralizer (((StandardUnitaryRegularExtensionR8.special F K hquad n p)).range)) (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) hCH m) = 1)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
local notation "tail" => A (powerElement H x)
variable (Qc : QuotientData L (∏ᶜ ambientFactors L (Fin n) r)
    (∏ᶜ radicalFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) true 1 r)
    (constantInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) k true 1 (unitEmbedding e.toRingHom ((toGU F K hquad n (l.val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e))))).val) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) r))
  (Tc : QuotientData L (∏ᶜ ambientFactors L (Fin n) r)
    (∏ᶜ imageFactors L (Fin n) ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) true 1 r)
    (imageInclusion L (Fin n) p ((ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) k true 1 (unitEmbedding e.toRingHom ((toGU F K hquad n (l.val * (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e))))).val) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) r (A (powerElement ((((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p)).subgroupOf (((SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam))).map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) ⊔ Subgroup.closure ({(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f),(SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f)} : Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))) x))))

local notation "X" => locus L (Fin n) p WF k true 1 Y C0 r tail hQuotient Qc Tc
local notation "full" => ConstantSkewLangFiberActionR8.action L (Fin n) p WF k true 1 Y C0 r N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha
local notation "normal" => ConstantSkewLangFiberActionR8.normalAction L (Fin n) p WF k true 1 Y C0 r N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower ha hNH hi
local notation "restricted" => (full).comp jB
local notation "onOriginal" => (normal).comp (((MonoidHom.id N).prodMap jM).comp (ePair).toMonoidHom)
local notation "originalMap" => (OddDualityFiberGeometryR2.normalInclusion N BB).comp (ePair).toMonoidHom
local notation "tuple0" => HomogeneousSkewOriginalPointCovarianceR8.tuple L r G (End.of psi) eta0
local notation "PG" => (∏ᶜ ambientFactors L (Fin n) r)
local notation "Phi" => skewWord L (Fin n) p k true 1 Y r tail
local notation "step" => radicalStep L (Fin n) p WF k true 1 r
local notation "hstep" => radical_square L (Fin n) p WF k true 1 Y C0 r tail
local notation "orbit" => canonicalOrbit L (Fin n) p WF k true 1 Y C0 r tail hQuotient Qc Tc
local notation "toQ" => HomogeneousLangFiberR8.toQuotient L Qc Tc Phi step hstep orbit

def fullAction : OddDualityFiberGeometryR2.Ambient N B0 →* Aut X := full

def restrictedAction : OddDualityFiberGeometryR2.Ambient N BB →* Aut X := restricted

def originalNormal : (standardSU F K hquad n) × MM →* Aut X := onOriginal

theorem original_normal_eq : onOriginal = (restricted).comp originalMap := by
  apply MonoidHom.ext
  intro z
  change normal (ee z.1, jM (lower z.2)) = full (jB
    (OddDualityFiberGeometryR2.normalInclusion N BB (ee z.1, lower z.2)))
  change normal (ee z.1, jM (lower z.2)) = full
    (OddDualityFiberGeometryR2.normalInclusion N B0 (ee z.1, jM (lower z.2)))
  exact (ConstantSkewLangFiberActionR8.normal_restriction L (Fin n) p WF k true 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hNH hi _).symm

include hKL hPerfect hSimple hn3 hC hCH hzero in
theorem diagonal_identity (z : Z) :
    restricted (VirtualDiagonalCentralizer.diagonalInclusion N BB
      (centralizer_le_stabilizer (F := F) (L := L) (d := d) (n := n) (lam := lam) (hn := hn) (hLang := hLang) (K := K) (hquad := hquad) (e := e) (p := p) (f := f) (k := k) (c := c) (hc := hc) (chi := chi) (hKL := hKL) (hn3 := hn3)) z) = 1 := by
  change full (VirtualDiagonalCentralizer.diagonalInclusion N B0 hC z) = 1
  exact ConstantSkewLangFiberActionR8.diagonal_identity L (Fin n) p WF k true 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hC hCH hzero z

include hNH hi in
theorem original_normal_on_lift (n0 : standardSU F K hquad n) (m0 : MM)
    (Z0 : Over (Spec (CommRingCat.of L))) (y : Z0 ⟶ X) (z : Z0 ⟶ (PG).X)
    (hy : y ≫ toQ = z ≫ Qc.quotientMap) :
    (y ≫ (restricted (originalMap (n0,m0))).hom) ≫ toQ =
      originalTranslation L n r (End.of psi) (eta0 n0) (eta0 m0.val) Z0 z ≫ Qc.quotientMap := by
  have hh := ConstantSkewLangFiberActionR8.normal_on_lift L (Fin n) p WF k true 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hNH hi
      (ee n0) (jM (lower m0)) Z0 y z hy
  have hm : HomogeneousLangFiberProductActionR8.normalToN N B0 (jM (lower m0)) = ee m0.val := by
    apply Subtype.ext
    rfl
  have hnpoint : eta (ee n0) = eta0 n0 :=
    SourceMixedFiberCoordinatesR8.Unitary.embedding_special (F := F) (L := L) (K := K) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq) n0
  have hmpoint : eta (HomogeneousLangFiberProductActionR8.normalToN N B0 (jM (lower m0))) =
      eta0 m0.val :=
    (congrArg eta hm).trans (SourceMixedFiberCoordinatesR8.Unitary.embedding_special
      (F := F) (L := L) (K := K) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq) m0.val)
  exact hh.trans (congrArg₂
    (fun a b : base L ⟶ (G).X =>
      originalTranslation L n r (End.of psi) a b Z0 z ≫ Qc.quotientMap) hnpoint hmpoint)

variable (hAmbient : IsReduced (∏ᶜ ambientFactors L (Fin n) r).X.left)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
  (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport L p)
  (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)

include hNH hi in
theorem original_normal_trace (z : (standardSU F K hquad n) × MM) :
    ClassicalCompactSupportInterfaceR8.eulerTrace C (geometry L (Fin n) p WF k true 1 Y C0 r tail hQuotient Qc Tc hAmbient hOrbit) ell onOriginal z =
      ClassicalCompactSupportInterfaceR8.eulerTrace C (geometry L (Fin n) p WF k true 1 Y C0 r tail hQuotient Qc Tc hAmbient hOrbit) ell restricted (originalMap z) := by
  have hh := ConstantSkewLangFiberActionR8.normal_restriction L (Fin n) p WF k true 1 Y C0 r
    N B0 H x A V hs ho hgen hpsi hQuotient Qc Tc eta FF hF hpower hK ha hNH hi
      (ee z.1, jM (lower z.2))
  have he : onOriginal z = restricted (originalMap z) := hh.symm
  exact congrArg (fun a : Aut X => ClassicalCompactSupportInterfaceR8.eulerTrace C
    (geometry L (Fin n) p WF k true 1 Y C0 r tail hQuotient Qc Tc hAmbient hOrbit) ell
      (MonoidHom.id (Aut X)) a) he

end Unitary

end Feit.SourceNoGraphConstantActionR36
