import Feit.SourceMixedLeviCompositionR8
import Feit.SourceMixedQuotientSchemeR8
import Feit.SpecialLinearSkewLeviImageR8
import Feit.SkewProductPolynomialPeriodR8

/-! The actual selected smaller-field mixed generator restricts to the SAME
Levi with full schematic image, also on its constant skew product. The
finite generator equality and canonical step arithmetic identify the
constructed lower composite; no scheme comparison or image is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceSelectedLeviImageR8
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) := hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

namespace General
open CyclicEndomorphismFixedR8 SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
variable (L : Type) [Field L] (M G : Grp (Over (Spec (CommRingCat.of L))))

def productIso (s : Aut M) (q : ℕ) : Aut (product M q) where
  hom := productMap s.hom q
  inv := productMap s.inv q
  hom_inv_id := by
    rw [SkewProductPolynomialPeriodR8.productMap_comp,s.hom_inv_id]
    apply Pi.hom_ext
    intro i
    simp only [productMap_projection,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    rw [SkewProductPolynomialPeriodR8.productMap_comp,s.inv_hom_id]
    apply Pi.hom_ext
    intro i
    simp only [productMap_projection,Category.comp_id,Category.id_comp]

theorem composite_diagonal_injective (a : End M) (q : ℕ)
    (ha : Function.Injective (productMap a q).hom.hom.left.appTop)
    (m : ℕ) (s : Aut M) : Function.Injective
      (productMap ((a^m : End M) ≫ s.hom) q).hom.hom.left.appTop := by
  have hp := SourceLeviIteratedPrimeImageR8.General.power_appTop_injective
    (product M q) (End.of (productMap a q)) ha m
  rw [SkewProductPolynomialPeriodR8.productMap_pow] at hp
  let E := productIso L M s q
  letI : IsIso E.hom.hom.hom.left := by
    change IsIso (((Grp.forget (Over (Spec (CommRingCat.of L)))) ⋙ Over.forget _).mapIso E).hom
    infer_instance
  rw [←SkewProductPolynomialPeriodR8.productMap_comp]
  exact hp.comp (ConcreteCategory.bijective_of_isIso E.hom.hom.hom.left.appTop).1

theorem image_kernel (j : M ⟶ G) (psiM : End M) (psi : End G)
    (sigmaM : Aut M) (sigma : Aut G)
    (hpsi : psiM ≫ j=j ≫ psi) (hsigma : j ≫ sigma.hom=sigmaM.hom ≫ j)
    (q : ℕ) [IsAffine G.X.left]
    (hdiag : Function.Injective (productMap psiM (q+1)).hom.hom.left.appTop) :
    ((productMap j (q+1)).hom.hom.left ≫ (skewEnd G sigma psi (q+1)).hom.hom.left).ker=
      (productMap j (q+1)).hom.hom.left.ker := by
  let E := CategoricalSkewRotationR8.rotation M sigmaM q
  letI : IsIso E.inv.hom.hom.left := by
    change IsIso (((Grp.forget (Over (Spec (CommRingCat.of L)))) ⋙ Over.forget _).mapIso E).inv
    infer_instance
  have hi : Function.Injective (skewEnd M sigmaM psiM (q+1)).hom.hom.left.appTop := by
    rw [CategoricalSkewRotationR8.skew_factor]
    exact hdiag.comp (ConcreteCategory.bijective_of_isIso E.inv.hom.hom.left.appTop).1
  letI := GroupSchemeFiniteProductGeometryR8.isAffine L (Fin (q+1)) (fun _=>G) (fun _=>inferInstance)
  have hs := congrArg (fun a : product M (q+1) ⟶ product G (q+1)=>a.hom.hom.left)
    (productMap_skew j sigmaM sigma psiM psi hsigma hpsi.symm (q+1))
  change (productMap j (q+1)).hom.hom.left ≫ (skewEnd G sigma psi (q+1)).hom.hom.left=
    (skewEnd M sigmaM psiM (q+1)).hom.hom.left ≫ (productMap j (q+1)).hom.hom.left at hs
  rw [hs]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _ hi
end General

namespace Linear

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

local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C0
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "into" => SourceMixedQuotientSchemeR8.Linear.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "MA" => SourceLinearB00LeviSchemeR8.leviAction F L p d n lam hn hLang z hgraph c2 hc2
local notation "aM" => SourceRegularLeviPrimeR8.Linear.mixedPsi F L p d n lam hn hLang false k c1 hc1 z hgraph
local notation "vA" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam false k c1 hc1

def lowerWord (l : LL) (b : Bool) : End M :=
  SourceMixedLeviCompositionR8.Linear.lowerMixed F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b (r0/r)

def lowerAction : H→*Aut M := (MA).comp into

local notation "KM" => lowerAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

theorem lowerAction_square (v0 : H) : j ≫ (KH v0).hom=(KM v0).hom ≫ j :=
  SourceLinearB00LeviSchemeR8.leviAction_square F L p d n lam hn hLang z hgraph c2 hc2 (into v0)

include hq  in
theorem step_eq (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) : k*(r0/r)=f/r := by
  have him := SourceLinearMixedOriginalFieldOrderR8.smaller_image F L p d n lam hn hLang z hgraph hKL hn3 f hq chi k c1 hc1 c2 hc2 hk
  have hd : r0∣f := by
    have hh := Subgroup.card_subgroup_dvd_card E0
    have hcard : Nat.card (F≃ₐ[ZMod p]F)=f :=
      (IsGalois.card_aut_eq_finrank (ZMod p) F).trans (StandardLinearNoGraphArithmeticR7.prime_degree F p f hq)
    simpa only [hcard] using hh
  exact (StandardRegularMixedWordR8.smaller_step f r0 r k hd him.1 hk).1

include hq  in
theorem selected_square (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) l b ≫ j=j ≫ psiOf x.val.left b (f/r) := by
  have hs := SourceMixedLeviCompositionR8.Linear.lowerMixed_square F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b (r0/r)
  change lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) l b ≫ j=
    j ≫ psiOf (reg l.val*t^(if b then 1 else 0)*a^(r0/r)).left b (k*(r0/r)) at hs
  rw [←hx,step_eq (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk] at hs
  exact hs

theorem selected_injective (l : LL) (b : Bool) : Function.Injective
    (lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) l b).hom.hom.left.appTop :=
  SourceMixedLeviCompositionR8.Linear.lowerMixed_appTop_injective F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b (r0/r)

include hq  in
theorem selected_image (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    (j ≫ psiOf x.val.left b (f/r)).hom.hom.left.ker=(j).hom.hom.left.ker := by
  have hs := SourceMixedLeviCompositionR8.Linear.mixed_image F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b (r0/r)
  change (j ≫ psiOf (reg l.val*t^(if b then 1 else 0)*a^(r0/r)).left b (k*(r0/r))).hom.hom.left.ker=(j).hom.hom.left.ker at hs
  rw [←hx,step_eq (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk] at hs
  exact hs

theorem selected_diagonal_injective (l : LL) (b : Bool) (q : ℕ) : Function.Injective
    (SkewEndomorphismNaturalityR8.productMap (lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) l b) (q+1)).hom.hom.left.appTop := by
  have ha : Function.Injective (SkewEndomorphismNaturalityR8.productMap aM (q+1)).hom.hom.left.appTop :=
    SpecialLinearSkewLeviImageR8.diagonal_appTop_injective L (Fin n) WF false vA
      (SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph false k c1 hc1)
      1 (GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L).one_mem
      p k 1 (unitEmbedding (algebraMap F L) (a).left) C0
      (SourceRegularLeviPrimeR8.Linear.source_matrix_equation F L p d n lam hn hLang false k c1 hc1) ⟨0,hn⟩ q
  exact General.composite_diagonal_injective L M aM (q+1) ha (r0/r)
    (MA (SourceMixedLeviCompositionR8.Linear.kernelElement F L p d n lam hn hLang z hgraph c2 hc2 l b))

include hq  in
theorem selected_product_image (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) (q : ℕ) :
    ((SkewEndomorphismNaturalityR8.productMap j (q+1)).hom.hom.left ≫
      (SkewGroupSchemeFixedR8.skewEnd G (KH (CyclicQuotientActionExtension.powerElement H x))
        (psiOf x.val.left b (f/r)) (q+1)).hom.hom.left).ker=
      (SkewEndomorphismNaturalityR8.productMap j (q+1)).hom.hom.left.ker := by
  letI := SpecialLinearStrictAlgebraicR8.ambient_isAffine L (Fin n)
  exact General.image_kernel L M G j (lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) l b) (psiOf x.val.left b (f/r))
    (KM (CyclicQuotientActionExtension.powerElement H x)) (KH (CyclicQuotientActionExtension.powerElement H x))
    (selected_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx)
    (lowerAction_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (CyclicQuotientActionExtension.powerElement H x)) q
    (selected_diagonal_injective (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) l b q)
end Linear

namespace Unitary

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
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C0
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
local notation "into" => SourceMixedQuotientSchemeR8.Unitary.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f)
local notation "MA" => SourceUnitaryB00LeviSchemeR8.leviAction F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2
local notation "aM" => SourceRegularLeviPrimeR8.Unitary.mixedPsi F L p d n lam hn hLang K hquad e f false k c1 hc1 z hgraph
local notation "vA" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam false k c1 hc1

def lowerWord (l : LL) (b : Bool) : End M :=
  SourceMixedLeviCompositionR8.Unitary.lowerMixed F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b (r0/r)

def lowerAction : H→*Aut M := (MA).comp into

local notation "KM" => lowerAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)

theorem lowerAction_square (v0 : H) : j ≫ (KH v0).hom=(KM v0).hom ≫ j :=
  SourceUnitaryB00LeviSchemeR8.leviAction_square F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 (into v0)

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem step_eq (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) : k*(r0/r)=f/r := by
  have him := SourceUnitaryMixedOriginalFieldOrderR8.smaller_image F L p d n lam hn hLang K hquad e f hq z hgraph hKL hn3 chi hgraphE k c1 hc1 c2 hc2 hk
  have hd : r0∣f := (StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic F K hquad n p hKL hn3 f hq chi hgraphE).2.1
  exact (StandardRegularMixedWordR8.smaller_step f r0 r k hd him.1 hk).1

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem selected_square (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hgraphE:=hgraphE) l b ≫ j=j ≫ psiOf x.val.left b (f/r) := by
  have hs := SourceMixedLeviCompositionR8.Unitary.lowerMixed_square F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b (r0/r)
  change lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hgraphE:=hgraphE) l b ≫ j=
    j ≫ psiOf (reg l.val*t^(if b then 1 else 0)*a^(r0/r)).left b (k*(r0/r)) at hs
  rw [←hx,step_eq (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hKL:=hKL) (hn3:=hn3) (hgraphE:=hgraphE) (hq:=hq) hk] at hs
  exact hs

theorem selected_injective (l : LL) (b : Bool) : Function.Injective
    (lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hgraphE:=hgraphE) l b).hom.hom.left.appTop :=
  SourceMixedLeviCompositionR8.Unitary.lowerMixed_appTop_injective F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b (r0/r)

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem selected_image (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    (j ≫ psiOf x.val.left b (f/r)).hom.hom.left.ker=(j).hom.hom.left.ker := by
  have hs := SourceMixedLeviCompositionR8.Unitary.mixed_image F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b (r0/r)
  change (j ≫ psiOf (reg l.val*t^(if b then 1 else 0)*a^(r0/r)).left b (k*(r0/r))).hom.hom.left.ker=(j).hom.hom.left.ker at hs
  rw [←hx,step_eq (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hKL:=hKL) (hn3:=hn3) (hgraphE:=hgraphE) (hq:=hq) hk] at hs
  exact hs

theorem selected_diagonal_injective (l : LL) (b : Bool) (q : ℕ) : Function.Injective
    (SkewEndomorphismNaturalityR8.productMap (lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hgraphE:=hgraphE) l b) (q+1)).hom.hom.left.appTop := by
  have ha : Function.Injective (SkewEndomorphismNaturalityR8.productMap aM (q+1)).hom.hom.left.appTop :=
    SpecialLinearSkewLeviImageR8.diagonal_appTop_injective L (Fin n) WF false vA
      (SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph false k c1 hc1)
      1 (GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L).one_mem
      p k 1 (unitEmbedding e.toRingHom (a).left.val) C0
      (SourceRegularLeviPrimeR8.Unitary.source_matrix_equation F L p d n lam hn hLang K hquad e f false k c1 hc1) ⟨0,hn⟩ q
  exact General.composite_diagonal_injective L M aM (q+1) ha (r0/r)
    (MA (SourceMixedLeviCompositionR8.Unitary.kernelElement F L p d n lam hn hLang K hquad e f z hgraph c2 hc2 l b))

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem selected_product_image (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) (q : ℕ) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ((SkewEndomorphismNaturalityR8.productMap j (q+1)).hom.hom.left ≫
      (SkewGroupSchemeFixedR8.skewEnd G (KH (CyclicQuotientActionExtension.powerElement H x))
        (psiOf x.val.left b (f/r)) (q+1)).hom.hom.left).ker=
      (SkewEndomorphismNaturalityR8.productMap j (q+1)).hom.hom.left.ker := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  letI := SpecialLinearStrictAlgebraicR8.ambient_isAffine L (Fin n)
  exact General.image_kernel L M G j (lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hgraphE:=hgraphE) l b) (psiOf x.val.left b (f/r))
    (KM (CyclicQuotientActionExtension.powerElement H x)) (KH (CyclicQuotientActionExtension.powerElement H x))
    (selected_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hKL:=hKL) (hn3:=hn3) (hgraphE:=hgraphE) (hq:=hq) hk x l b hx)
    (lowerAction_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (CyclicQuotientActionExtension.powerElement H x)) q
    (selected_diagonal_injective (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hgraphE:=hgraphE) l b q)
end Unitary
end Feit.SourceSelectedLeviImageR8
