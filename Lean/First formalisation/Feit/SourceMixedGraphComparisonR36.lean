import Feit.SourceMixedExplicitNormalActionR10
import Feit.SourceMixedVaryingCompactSupportR9

/-! The original graph-present Type A generator and lower character are fixed once.
The normal-product BDR input, native varying reduction, ordinary DL formula and
independent rank sign derive the constant contraction used by the retained cover.
No normalization, new action, comparison conclusion or second witness is input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

namespace Feit.SourceMixedGraphComparisonR36.Linear


attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Linear.overFiniteLimits

attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Linear.groupFiniteLimits

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Linear.torusFintype

variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "actG" => StandardLinearRegularMatrixR8.regularGAction F n p
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "E0" => StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi
local notation "r0" => Nat.card E0
variable (k : ℕ)
variable (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : Ext)
local notation "t" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : Ext)
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
local notation "pi" => StandardLinearRegularPreferredR8.fieldProjection F n p
local notation "right" => StandardLinearRegularPreferredR8.right F n p
local notation "field" => MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)

local notation "act" => StandardLinearRegularExtensionR8.action F n p
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t

local notation "Q" => (SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))
local notation "J1" => SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi

local notation "r" => Nat.card Q
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c2 hc2
local notation "Kact" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2
local notation "Uact" => SourceLinearB00StrictSchemeR8.strictAction F L p d n lam hn hLang z hgraph c2 hc2
local notation "ui" => SourceLinearB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Linear.morphism F L n p
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1


local notation "H" => (J1).subgroupOf BB


local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)


local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) (W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm)
local notation "UH" => SourceMixedQuotientSchemeR8.Linear.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)



local notation "NN" => (sp).range
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Linear.specialNormal

local notation "eta" => SourceMixedFiberCoordinatesR8.Linear.embedding (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq)
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "hC" => SourceMixedFiberCoordinatesR8.Linear.centralizer_le_B (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3)


local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardLinearRegularExtensionR8.special_injective F n p)


open ClassicalCompactSupportInterfaceR8
open VirtualFiberProduct FiniteBimoduleContractionR8
local notation "lower" => SourceMixedFixedCompactSupportR8.Linear.lowerEquiv (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

local notation "lower0" => SkewLeviOriginalContractionTransportR9.lowerEquiv NN BB lower
local notation "AA0" => SkewLeviFiberCoverRestrictionR9.cover NN BB
local notation "NN0" => SkewLeviFiberCoverRestrictionR9.normal NN BB
local notation "BB0" => SkewLeviFiberCoverRestrictionR9.lower NN BB
local notation "eCoverN" => SkewLeviFiberCoverRestrictionR9.normalEquiv NN BB
local notation "eCoverM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv NN BB
local notation "hCC0" => SkewLeviFiberCoverRestrictionR9.centralizer_le_lower NN BB hC
local notation "chiCover" => VirtualFiberProduct.pullbackIrr eCoverN (VirtualFiberProduct.pullbackIrr (ee).symm chi)


variable (x : (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : (StandardLinearRegularExtensionR8.Extension F n p))) ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : (StandardLinearRegularExtensionR8.Extension F n p))))) (b : Bool) (m : ℕ)
variable (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/(Nat.card ((SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))))))
variable (ho : orderOf (QuotientGroup.mk' (((SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : (StandardLinearRegularExtensionR8.Extension F n p))) ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : (StandardLinearRegularExtensionR8.Extension F n p))))) x)=m+1)
variable (hgen : Subgroup.zpowers (QuotientGroup.mk' (((SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : (StandardLinearRegularExtensionR8.Extension F n p))) ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : (StandardLinearRegularExtensionR8.Extension F n p))))) x)=⊤)
variable (hpower : (End.of ((StandardRegularPrimeSchemeR8.Linear.morphism F L n p) x.val.left b (f/(Nat.card ((SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F)))))))^(m+1)=
  (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1) ≫ ((SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)) (CyclicQuotientActionExtension.powerElement (((SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : (StandardLinearRegularExtensionR8.Extension F n p))) ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : (StandardLinearRegularExtensionR8.Extension F n p))))) x)).hom)
local notation "Yfix" => unitEmbedding (algebraMap F L) x.val.left
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (Qc : AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) b 1 m) (ConstantSkewSpecialLinearLangR8.constantInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) (f/(Nat.card ((SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))))) b 1 (unitEmbedding (algebraMap F L) x.val.left) (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) m)) (Tc : AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) b 1 m) (ConstantSkewSpecialLinearLangR8.imageInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm) (f/(Nat.card ((SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))))) b 1 (unitEmbedding (algebraMap F L) x.val.left) (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang) m ((SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)) (CyclicQuotientActionExtension.powerElement (((SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : (StandardLinearRegularExtensionR8.Extension F n p))) ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : (StandardLinearRegularExtensionR8.Extension F n p))))) x))))

local notation "hs0" => (fun v : H => SourceMixedQuotientSchemeR8.Linear.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) v)
local notation "hpsi0" => SourceMixedQuotientSchemeR8.Linear.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw
local notation "hf0" => SourceMixedFiberCoordinatesR8.Linear.embedding_fixed (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq)
local notation "hK0" => SourceMixedFiberCoordinatesR8.Linear.subgroup_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq)
local notation "ha0" => SourceMixedFiberCoordinatesR8.Linear.generator_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b (f/r) hw
local notation "hinner0" => SourceMixedFiberCoordinatesR8.Linear.normal_inner (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq)
local notation "hzero0" => SourceMixedFiberCoordinatesR8.Linear.centralizer_zero (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3)
local notation "hNH0" => SourceMixedFiberSchemeR8.Linear.special_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi
local notation "hCH0" => SourceMixedFiberSchemeR8.Linear.centralizer_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hKL hn3
local notation "full" => ConstantSkewLangFiberActionR8.action L (Fin n) p WF (f/r) b 1 Yfix C0 m
  NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower hK0 ha0
local notation "normal0" => ConstantSkewLangFiberActionR8.normalAction L (Fin n) p WF (f/r) b 1 Yfix C0 m
  NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower ha0 hNH0 hinner0
local notation "originalNormal" => (normal0).comp (((ee).prodCongr lower).toMonoidHom)

variable (hAmbient : IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X.left)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "Xfix" => ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 m
  (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit

local notation "sv" => VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 f false 1 m
  (SourceMixedVaryingLangR8.Linear.powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x) hpower hQuotient ⟨0,hn⟩ hOrbit
local notation "av" => SourceMixedVaryingLangR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b (f/r) m hpower hQuotient
local notation "so" => VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF (f/r) b 1 Yfix C0 f false 1 m hQuotient ⟨0,hn⟩ hOrbit
local notation "ao" => SourceMixedVaryingReductionR8.Linear.originalAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b (f/r) m hQuotient

/-- The original common cover after deriving its signed comparison on the same x and beta. -/
theorem original_cover_of_bdr_and_dl
    (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)
    (bdShift rank : ℕ) (beta : Irr MM) (R : (SpecialLinearGroup (Fin n) F) → ℂ)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)
    (hInt : IntegerTraceInput C) (hproper : NN ⊓ BB < NN)
    (hbeta : ∀ v : BB, ∀ u : MM, beta ((lower).symm
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB v (lower u))) = beta u)
    (hfields : chi.field ≤ beta.field)
    (hBDR : FiniteBimoduleContractionR8.contract (eulerTrace C Xfix ell originalNormal)
      (beta : MM → ℂ) = fun g => (-1 : ℂ)^bdShift *
        FiniteBimoduleContractionR8.contract (eulerTrace C sv ell av) (beta : MM → ℂ) g)
    (hDL : FiniteBimoduleContractionR8.contract (eulerTrace C so ell ao)
      (beta : MM → ℂ) = R)
    (hSigned : ∀ g, chi g = (-1 : ℂ)^rank * R g)
    (hBrauer : ∀ (GG : Type) [Group GG] [Finite GG], BrauerRealisationInput GG) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ α : NormalizedCentralCocycle (AA0 ⧸ NN0) Z,
        Function.Surjective (CentralCocycleExtension.projection NN0 α) ∧
        Function.Injective (CentralCocycleExtension.normalInclusion NN0 α) ∧
        (∀ n : NN0, CentralCocycleExtension.projection NN0 α (CentralCocycleExtension.normalInclusion NN0 α n) = (n : AA0)) ∧
        CentralCocycleExtension.lower NN0 α BB0 = (BB0).comap (CentralCocycleExtension.projection NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊔ CentralCocycleExtension.lower NN0 α BB0 = ⊤ ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 = ((BB0).subgroupOf NN0).map (CentralCocycleExtension.normalInclusion NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 < CentralCocycleExtension.normal NN0 α ∧
        (CentralCocycleExtension.projection NN0 α).ker ≤ Subgroup.center (CentralCocycleExtension.Extension NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) =
          (Subgroup.centralizer (NN0 : Set AA0)).comap (CentralCocycleExtension.projection NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) ≤ CentralCocycleExtension.lower NN0 α BB0 ∧
        ∃ X : Irr (CentralCocycleExtension.Extension NN0 α), ∃ Y : Irr (CentralCocycleExtension.lower NN0 α BB0),
          (∀ n : NN0, X (CentralCocycleExtension.normalInclusion NN0 α n) = chiCover n) ∧
          (∀ m : (NN0).subgroupOf BB0, Y (CentralCocycleExtension.lowerNormalInclusion NN0 α BB0 m) = (VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta)) m) ∧
          (∀ c : Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)),
            X c.val / X 1 =
              Y ⟨c.val, CentralCocycleExtension.centralizer_normal_le_lower NN0 α BB0 hCC0 c.property⟩ / Y 1) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure ((VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta))).field σ →
            ∃ tau : (CentralCocycleExtension.Extension NN0 α ⧸ CentralCocycleExtension.normal NN0 α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.Extension NN0 α)) σ X =
                X.twist (tau.comp (QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α))) ∧
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.lower NN0 α BB0)) σ Y =
                Y.twist (tau.comp ((QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α)).comp (CentralCocycleExtension.lower NN0 α BB0).subtype))) := by
  have hred := SourceMixedVaryingCompactSupportR9.Linear.contract_reduction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq)
    x b (f/r) m hpower hQuotient hOrbit hProduct C hSupport hIso ell (beta : MM → ℂ)
  have hsign : (-1 : ℂ)^rank * (-1 : ℂ)^rank = 1 := by
    rw [← mul_pow]
    simp
  have hR (g : SpecialLinearGroup (Fin n) F) : R g = (-1 : ℂ)^rank * chi g := by
    calc
      R g = 1 * R g := (one_mul _).symm
      _ = ((-1 : ℂ)^rank * (-1 : ℂ)^rank) * R g := by rw [hsign]
      _ = (-1 : ℂ)^rank * chi g := by rw [hSigned, mul_assoc]
  have hcomparison : FiniteBimoduleContractionR8.contract
      (eulerTrace C Xfix ell originalNormal) (beta : MM → ℂ) =
        fun g => (-1 : ℂ)^(bdShift + rank) * chi g := by
    rw [hBDR, hred, hDL]
    funext g
    rw [hR, pow_add, mul_assoc]
  exact SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3)
    (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower)
    (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) (hAmbient:=hAmbient) (hOrbit:=hOrbit)
    C ell (bdShift + rank) beta hInt hproper hbeta hfields hcomparison hBrauer

end Feit.SourceMixedGraphComparisonR36.Linear

namespace Feit.SourceMixedGraphComparisonR36.Unitary


attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.overFiniteLimits

attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.groupFiniteLimits

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.torusFintype

variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.finiteSpecial

variable [Algebra (ZMod p) K]
variable (f : ℕ) (hq : Nat.card F=p^f)
open SourceUnitaryFixedReindexR6

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "actG" => StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)
variable (k : ℕ)
variable (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : Ext)
local notation "t" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : Ext)
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p a t
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t

local notation "Q" => (SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))
local notation "J1" => SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi

local notation "r" => Nat.card Q
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f W c2 hc2
local notation "Kact" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq
local notation "Uact" => SourceUnitaryB00StrictSchemeR8.strictAction F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2
local notation "ui" => SourceUnitaryB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1


local notation "H" => (J1).subgroupOf BB

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)


local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) (W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm)
local notation "UH" => SourceMixedQuotientSchemeR8.Unitary.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)



local notation "NN" => (sp).range
attribute [local instance] Feit.SourceMixedExplicitNormalActionR10.Unitary.specialNormal

local notation "eta" => SourceMixedFiberCoordinatesR8.Unitary.embedding (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "hC" => SourceMixedFiberCoordinatesR8.Unitary.centralizer_le_B (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (K:=K) (hquad:=hquad) (e:=e) (hKL:=hKL) (hn3:=hn3)


local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)


open ClassicalCompactSupportInterfaceR8
open VirtualFiberProduct FiniteBimoduleContractionR8
local notation "lower" => SourceMixedFixedCompactSupportR8.Unitary.lowerEquiv (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)

local notation "lower0" => SkewLeviOriginalContractionTransportR9.lowerEquiv NN BB lower
local notation "AA0" => SkewLeviFiberCoverRestrictionR9.cover NN BB
local notation "NN0" => SkewLeviFiberCoverRestrictionR9.normal NN BB
local notation "BB0" => SkewLeviFiberCoverRestrictionR9.lower NN BB
local notation "eCoverN" => SkewLeviFiberCoverRestrictionR9.normalEquiv NN BB
local notation "eCoverM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv NN BB
local notation "hCC0" => SkewLeviFiberCoverRestrictionR9.centralizer_le_lower NN BB hC
local notation "chiCover" => VirtualFiberProduct.pullbackIrr eCoverN (VirtualFiberProduct.pullbackIrr (ee).symm chi)


variable (x : (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) (b : Bool) (m : ℕ)
variable (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/(Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))))
variable (ho : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  orderOf (QuotientGroup.mk' (((SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) x)=m+1)
variable (hgen : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  Subgroup.zpowers (QuotientGroup.mk' (((SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) x)=⊤)
variable (hpower : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  (End.of ((StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e) x.val.left b (f/(Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f)))))))^(m+1)=
  (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1) ≫ ((SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)) (CyclicQuotientActionExtension.powerElement (((SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) x)).hom)
local notation "Yfix" => unitEmbedding e.toRingHom x.val.left.val
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (Qc : AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) b 1 m) (ConstantSkewSpecialLinearLangR8.constantInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) (f/(Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))) b 1 (unitEmbedding e.toRingHom x.val.left.val) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) m)) (Tc : letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L (Fin n) ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) b 1 m) (ConstantSkewSpecialLinearLangR8.imageInclusion L (Fin n) p ((ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm) (f/(Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))) b 1 (unitEmbedding e.toRingHom x.val.left.val) (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) m ((SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)) (CyclicQuotientActionExtension.powerElement (((SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)).subgroupOf (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) x))))


local notation "hs0" => (fun v : H => SourceMixedQuotientSchemeR8.Unitary.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) v)
local notation "hpsi0" => SourceMixedQuotientSchemeR8.Unitary.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) x b hw
local notation "hf0" => SourceMixedFiberCoordinatesR8.Unitary.embedding_fixed (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
local notation "hK0" => SourceMixedFiberCoordinatesR8.Unitary.subgroup_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
local notation "ha0" => SourceMixedFiberCoordinatesR8.Unitary.generator_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) x b (f/r) hw
local notation "hinner0" => SourceMixedFiberCoordinatesR8.Unitary.normal_inner (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
local notation "hzero0" => SourceMixedFiberCoordinatesR8.Unitary.centralizer_zero (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hKL:=hKL) (hn3:=hn3)
local notation "hNH0" => SourceMixedFiberSchemeR8.Unitary.special_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
local notation "hCH0" => SourceMixedFiberSchemeR8.Unitary.centralizer_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi hKL hn3
local notation "full" => ConstantSkewLangFiberActionR8.action L (Fin n) p WF (f/r) b 1 Yfix C0 m
  NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower hK0 ha0
local notation "normal0" => ConstantSkewLangFiberActionR8.normalAction L (Fin n) p WF (f/r) b 1 Yfix C0 m
  NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower ha0 hNH0 hinner0
local notation "originalNormal" => (normal0).comp (((ee).prodCongr lower).toMonoidHom)

variable (hAmbient : IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X.left)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "Xfix" => ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 m
  (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit

local notation "sv" => VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 f true 1 m
  (SourceMixedVaryingLangR8.Unitary.powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) x) hpower hQuotient ⟨0,hn⟩ hOrbit
local notation "av" => SourceMixedVaryingLangR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) x b (f/r) m hpower hQuotient
local notation "so" => VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF (f/r) b 1 Yfix C0 f true 1 m hQuotient ⟨0,hn⟩ hOrbit
local notation "ao" => SourceMixedVaryingReductionR8.Unitary.originalAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) x b (f/r) m hQuotient

/-- The original common cover after deriving its signed comparison on the same x and beta. -/
theorem original_cover_of_bdr_and_dl
    (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)
    (bdShift rank : ℕ) (beta : Irr MM) (R : (standardSU F K hquad n) → ℂ)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)
    (hInt : IntegerTraceInput C) (hproper : NN ⊓ BB < NN)
    (hbeta : ∀ v : BB, ∀ u : MM, beta ((lower).symm
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB v (lower u))) = beta u)
    (hfields : chi.field ≤ beta.field) :
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ∀ (hBDR : FiniteBimoduleContractionR8.contract (eulerTrace C Xfix ell originalNormal)
      (beta : MM → ℂ) = fun g => (-1 : ℂ)^bdShift *
        FiniteBimoduleContractionR8.contract (eulerTrace C sv ell av) (beta : MM → ℂ) g)
    (hDL : FiniteBimoduleContractionR8.contract (eulerTrace C so ell ao)
      (beta : MM → ℂ) = R)
    (hSigned : ∀ g, chi g = (-1 : ℂ)^rank * R g)
    (hBrauer : ∀ (GG : Type) [Group GG] [Finite GG], BrauerRealisationInput GG),
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ α : NormalizedCentralCocycle (AA0 ⧸ NN0) Z,
        Function.Surjective (CentralCocycleExtension.projection NN0 α) ∧
        Function.Injective (CentralCocycleExtension.normalInclusion NN0 α) ∧
        (∀ n : NN0, CentralCocycleExtension.projection NN0 α (CentralCocycleExtension.normalInclusion NN0 α n) = (n : AA0)) ∧
        CentralCocycleExtension.lower NN0 α BB0 = (BB0).comap (CentralCocycleExtension.projection NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊔ CentralCocycleExtension.lower NN0 α BB0 = ⊤ ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 = ((BB0).subgroupOf NN0).map (CentralCocycleExtension.normalInclusion NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 < CentralCocycleExtension.normal NN0 α ∧
        (CentralCocycleExtension.projection NN0 α).ker ≤ Subgroup.center (CentralCocycleExtension.Extension NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) =
          (Subgroup.centralizer (NN0 : Set AA0)).comap (CentralCocycleExtension.projection NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) ≤ CentralCocycleExtension.lower NN0 α BB0 ∧
        ∃ X : Irr (CentralCocycleExtension.Extension NN0 α), ∃ Y : Irr (CentralCocycleExtension.lower NN0 α BB0),
          (∀ n : NN0, X (CentralCocycleExtension.normalInclusion NN0 α n) = chiCover n) ∧
          (∀ m : (NN0).subgroupOf BB0, Y (CentralCocycleExtension.lowerNormalInclusion NN0 α BB0 m) = (VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta)) m) ∧
          (∀ c : Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)),
            X c.val / X 1 =
              Y ⟨c.val, CentralCocycleExtension.centralizer_normal_le_lower NN0 α BB0 hCC0 c.property⟩ / Y 1) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure ((VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta))).field σ →
            ∃ tau : (CentralCocycleExtension.Extension NN0 α ⧸ CentralCocycleExtension.normal NN0 α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.Extension NN0 α)) σ X =
                X.twist (tau.comp (QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α))) ∧
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.lower NN0 α BB0)) σ Y =
                Y.twist (tau.comp ((QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α)).comp (CentralCocycleExtension.lower NN0 α BB0).subtype))) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  intro hBDR hDL hSigned hBrauer
  have hred := SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
    x b (f/r) m hpower hQuotient hOrbit hProduct C hSupport hIso ell (beta : MM → ℂ)
  have hsign : (-1 : ℂ)^rank * (-1 : ℂ)^rank = 1 := by
    rw [← mul_pow]
    simp
  have hR (g : standardSU F K hquad n) : R g = (-1 : ℂ)^rank * chi g := by
    calc
      R g = 1 * R g := (one_mul _).symm
      _ = ((-1 : ℂ)^rank * (-1 : ℂ)^rank) * R g := by rw [hsign]
      _ = (-1 : ℂ)^rank * chi g := by rw [hSigned, mul_assoc]
  have hcomparison : FiniteBimoduleContractionR8.contract
      (eulerTrace C Xfix ell originalNormal) (beta : MM → ℂ) =
        fun g => (-1 : ℂ)^(bdShift + rank) * chi g := by
    rw [hBDR, hred, hDL]
    funext g
    rw [hR, pow_add, mul_assoc]
  exact SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hKL:=hKL) (hn3:=hn3)
    (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower)
    (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) (hAmbient:=hAmbient) (hOrbit:=hOrbit)
    C ell (bdShift + rank) beta hInt hproper hbeta hfields hcomparison hBrauer

end Feit.SourceMixedGraphComparisonR36.Unitary
