import Feit.SourceMixedOriginalCommonCoverR9

/-! WORK DRAFT: the original constant Lang carrier with its explicit full
fibre action, exact original normal restriction and diagonal identity.
All structural action witnesses are derived from the original source data.
The final common-cover endpoint keeps the genuine signed contraction on the
actual constant normal action explicit. No constant-to-varying comparison,
new input, or equality with an existentially chosen action is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedExplicitNormalActionR10.Linear

local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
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
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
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
local instance specialNormal : (NN).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardLinearRegularExtensionR8.special_conjugation F n p)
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

/-- The full centralizer acts diagonally as the identity on the literal carrier. -/
theorem fullAction_diagonal (cc : VirtualDiagonalCentralizer.centralizer NN) :
    full (VirtualDiagonalCentralizer.diagonalInclusion NN BB hC cc)=1 :=
  ConstantSkewLangFiberActionR8.diagonal_identity L (Fin n) p WF (f/r) b 1 Yfix C0 m
    NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower hK0 ha0
    hC hCH0 hzero0 cc

/-- Equality with the actual two-sided constant Lang action in original coordinates. -/
theorem fullAction_original_normal (nm : (SpecialLinearGroup (Fin n) F) × MM) :
    full (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2)) =
      originalNormal nm :=
  ConstantSkewLangFiberActionR8.normal_restriction L (Fin n) p WF (f/r) b 1 Yfix C0 m
    NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower hK0 ha0
    hNH0 hinner0 (ee nm.1,lower nm.2)

variable (hAmbient : IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X.left)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "Xfix" => ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 m
  (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit

/-- Restriction leaves the fixed compact-support trace unchanged. -/
theorem eulerTrace_original_normal (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)
    (nm : (SpecialLinearGroup (Fin n) F) × MM) :
    eulerTrace C Xfix ell full
        (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2)) =
      eulerTrace C Xfix ell originalNormal nm := by
  change eulerTrace C Xfix ell (MonoidHom.id (Aut (Xfix).obj))
      (full (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2))) =
    eulerTrace C Xfix ell (MonoidHom.id (Aut (Xfix).obj)) (originalNormal nm)
  exact congrArg (fun aa => eulerTrace C Xfix ell (MonoidHom.id (Aut (Xfix).obj)) aa)
    (fullAction_original_normal (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower) (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) nm)

/-- The complete common central cover for the SAME-x actual compact-support action. -/
theorem original_finite_common_cover
    (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)
    (shift : ℕ) (beta : Irr MM) (hInt : IntegerTraceInput C)
    (hproper : NN ⊓ BB < NN)
    (hbeta : ∀b : BB,∀m : MM,beta ((lower).symm
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB b (lower m)))=beta m)
    (hfields : chi.field ≤ beta.field)
    (hcomparison : FiniteBimoduleContractionR8.contract
      (eulerTrace C Xfix ell originalNormal)
      (beta : MM → ℂ)=fun n => (-1:ℂ)^shift*chi n)
    (hBrauer : ∀ (GG : Type) [Group GG] [Finite GG],BrauerRealisationInput GG) :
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
  refine SourceMixedOriginalCommonCoverR9.Linear.original_finite_common_cover
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) C Xfix ell full (fullAction_diagonal (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower) (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) (hKL:=hKL) (hn3:=hn3))
    shift beta hInt hproper hbeta hfields ?_ hBrauer
  have ht : (fun nm : (SpecialLinearGroup (Fin n) F) × MM => eulerTrace C Xfix ell full
      (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2))) =
      eulerTrace C Xfix ell originalNormal := by
    funext nm
    exact eulerTrace_original_normal (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower) (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) (hAmbient:=hAmbient) (hOrbit:=hOrbit) C ell nm
  rw [ht]
  exact hcomparison

end Feit.SourceMixedExplicitNormalActionR10.Linear

namespace Feit.SourceMixedExplicitNormalActionR10.Unitary

local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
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
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
local instance finiteSpecial : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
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
local instance specialNormal : (NN).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)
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

/-- The full centralizer acts diagonally as the identity on the literal carrier. -/
theorem fullAction_diagonal (cc : VirtualDiagonalCentralizer.centralizer NN) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    full (VirtualDiagonalCentralizer.diagonalInclusion NN BB hC cc)=1 := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  exact ConstantSkewLangFiberActionR8.diagonal_identity L (Fin n) p WF (f/r) b 1 Yfix C0 m
    NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower hK0 ha0
    hC hCH0 hzero0 cc

/-- Equality with the actual two-sided constant Lang action in original coordinates. -/
theorem fullAction_original_normal (nm : (standardSU F K hquad n) × MM) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    full (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2)) =
      originalNormal nm := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  exact ConstantSkewLangFiberActionR8.normal_restriction L (Fin n) p WF (f/r) b 1 Yfix C0 m
    NN BB H x KH UH hs0 ho hgen hpsi0 hQuotient Qc Tc eta Fscheme hf0 hpower hK0 ha0
    hNH0 hinner0 (ee nm.1,lower nm.2)

variable (hAmbient : IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X.left)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "Xfix" => ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Yfix C0 m
  (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit

/-- Restriction leaves the fixed compact-support trace unchanged. -/
theorem eulerTrace_original_normal (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)
    (nm : (standardSU F K hquad n) × MM) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    eulerTrace C Xfix ell full
        (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2)) =
      eulerTrace C Xfix ell originalNormal nm := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  change eulerTrace C Xfix ell (MonoidHom.id (Aut (Xfix).obj))
      (full (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2))) =
    eulerTrace C Xfix ell (MonoidHom.id (Aut (Xfix).obj)) (originalNormal nm)
  exact congrArg (fun aa => eulerTrace C Xfix ell (MonoidHom.id (Aut (Xfix).obj)) aa)
    (fullAction_original_normal (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower) (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) nm)

/-- The complete common central cover for the SAME-x actual compact-support action. -/
theorem original_finite_common_cover
    (C : PublishedCompactSupport L p) (ell : CoefficientPrime p)
    (shift : ℕ) (beta : Irr MM) (hInt : IntegerTraceInput C)
    (hproper : NN ⊓ BB < NN)
    (hbeta : ∀b : BB,∀m : MM,beta ((lower).symm
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB b (lower m)))=beta m)
    (hfields : chi.field ≤ beta.field) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ∀ (hcomparison : FiniteBimoduleContractionR8.contract
      (eulerTrace C Xfix ell originalNormal)
      (beta : MM → ℂ)=fun n => (-1:ℂ)^shift*chi n)
    (hBrauer : ∀ (GG : Type) [Group GG] [Finite GG],BrauerRealisationInput GG),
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
  intro hcomparison hBrauer
  refine SourceMixedOriginalCommonCoverR9.Unitary.original_finite_common_cover
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) (K:=K) (hquad:=hquad) (e:=e) C Xfix ell full (fullAction_diagonal (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower) (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) (hKL:=hKL) (hn3:=hn3))
    shift beta hInt hproper hbeta hfields ?_ hBrauer
  have ht : (fun nm : (standardSU F K hquad n) × MM => eulerTrace C Xfix ell full
      (OddDualityFiberGeometryR2.normalInclusion NN BB (ee nm.1,lower nm.2))) =
      eulerTrace C Xfix ell originalNormal := by
    funext nm
    exact eulerTrace_original_normal (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (x:=x) (b:=b) (m:=m) (hw:=hw) (ho:=ho) (hgen:=hgen) (hpower:=hpower) (hQuotient:=hQuotient) (Qc:=Qc) (Tc:=Tc) (hAmbient:=hAmbient) (hOrbit:=hOrbit) C ell nm
  rw [ht]
  exact hcomparison

end Feit.SourceMixedExplicitNormalActionR10.Unitary
