import Feit.SpecialLinearSkewProductImageR8
import Feit.SourceMixedQuotientSchemeR8

/-! The actual smaller character-field generator determines its own first
radical image and constant-product image. Its optional graph component,
full left matrix, original conjugator and literal quotient power element
are retained. The product length is the actual field-image cardinal.
No image, commutation or action-comparison premise is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedFirstImageR8
private theorem powerElement_fixed {B : Type*} [Group B]
    (H : Subgroup B) [H.Normal] (x : B) :
    conjugationAction H x (CyclicQuotientActionExtension.powerElement H x)=
      CyclicQuotientActionExtension.powerElement H x := by
  apply Subtype.ext
  change x*x^orderOf (QuotientGroup.mk' H x)*x⁻¹=x^orderOf (QuotientGroup.mk' H x)
  rw [←pow_succ',pow_succ,mul_inv_cancel_right]
private theorem powerElement_commutes {B : Type*} [Group B]
    (H : Subgroup B) [H.Normal] (x : B)
    {C : Type*} [Category C] (G : C) (A : H → Aut G) (psi : G ⟶ G)
    (h : ∀v : H,(A v).hom ≫ psi=psi ≫ (A (conjugationAction H x v)).hom) :
    (A (CyclicQuotientActionExtension.powerElement H x)).hom ≫ psi=
      psi ≫ (A (CyclicQuotientActionExtension.powerElement H x)).hom := by
  have hc := h (CyclicQuotientActionExtension.powerElement H x)
  rw [powerElement_fixed] at hc
  exact hc
end Feit.SourceMixedFirstImageR8

namespace Feit.SourceMixedFirstImageR8.Linear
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

variable [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (f : ℕ) (chi : Irr (SpecialLinearGroup (Fin n) F))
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

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "UH" => SourceMixedQuotientSchemeR8.Linear.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
variable (x : BB) (b : Bool)
  (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r))
local notation "Y" => unitEmbedding (algebraMap F L) x.val.left
local notation "ss" => CyclicQuotientActionExtension.powerElement H x
local notation "sigma" => KH ss
local notation "sigma0" => UH ss
local notation "psi" => psiOf x.val.left b (f/r)

include x hw in
theorem power_commutes : (sigma).hom ≫ psi=psi ≫ (sigma).hom := by
  have hinter := SourceMixedQuotientSchemeR8.Linear.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw ss
  exact hinter.trans (congrArg (fun v : H => psi ≫ (KH v).hom)
    (Feit.SourceMixedFirstImageR8.powerElement_fixed H x))

abbrev firstImageGroup := SpecialLinearSkewStrictFamilyR8.group L (Fin n) WF b 1 1

include x in
def firstImageInclusion : firstImageGroup F L d n lam z hgraph b ⟶ G :=
  SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF (f/r) b 1 Y C0 1

include x hw in
def firstImageAutomorphism : Aut (firstImageGroup F L d n lam z hgraph b) :=
  SpecialLinearSkewProductImageR8.firstImageAutomorphism L (Fin n) p WF (f/r) b 1 Y C0 sigma sigma0
    (SourceMixedQuotientSchemeR8.Linear.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) ss)
    (power_commutes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw)

include x hw in
theorem head_square :
    SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF (f/r) b 1 Y C0 1 ≫ (sigma).inv=
      (firstImageAutomorphism (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw).inv ≫
        SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF (f/r) b 1 Y C0 1 :=
  SpecialLinearSkewProductImageR8.head_square L (Fin n) p WF (f/r) b 1 Y C0 sigma sigma0
    (SourceMixedQuotientSchemeR8.Linear.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) ss)
    (power_commutes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw)

include x in
theorem product_image (q : ℕ) :
    ((SpecialLinearSkewProductImageR8.sourceInclusion L (Fin n) p WF (f/r) b 1 Y C0 q).hom.hom.left ≫
      (SkewGroupSchemeFixedR8.skewEnd G sigma psi (q+1)).hom.hom.left).ker=
        (SpecialLinearSkewProductImageR8.targetInclusion L (Fin n) p WF (f/r) b 1 Y C0 q sigma).hom.hom.left.ker :=
  SpecialLinearSkewProductImageR8.image_kernel L (Fin n) p WF (f/r) b 1 Y C0 q sigma

theorem field_order_pos : 0<r := by
  have hp := (SourceLinearMixedRegularFieldImageR8.image_data F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).2.1
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,Nat.div_zero] at hp
  exact Nat.lt_irrefl _ hp

include x in
theorem exists_actual_product_image : ∃q : ℕ,r=q+1 ∧
    ((SpecialLinearSkewProductImageR8.sourceInclusion L (Fin n) p WF (f/r) b 1 Y C0 q).hom.hom.left ≫
      (SkewGroupSchemeFixedR8.skewEnd G sigma psi (q+1)).hom.hom.left).ker=
        (SpecialLinearSkewProductImageR8.targetInclusion L (Fin n) p WF (f/r) b 1 Y C0 q sigma).hom.hom.left.ker := by
  have hr := field_order_pos (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  refine ⟨r-1,?_,product_image (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b (r-1)⟩
  omega

end Feit.SourceMixedFirstImageR8.Linear

namespace Feit.SourceMixedFirstImageR8.Unitary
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

variable [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (chi : Irr (standardSU F K hquad n))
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
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
local notation "UH" => SourceMixedQuotientSchemeR8.Unitary.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
variable (x : SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi
    (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f)
    (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f)) (b : Bool)
  (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r))
local notation "Y" => unitEmbedding e.toRingHom x.val.left.val
local notation "ss" => (letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi; CyclicQuotientActionExtension.powerElement H x)
local notation "sigma" => KH ss
local notation "sigma0" => UH ss
local notation "psi" => psiOf x.val.left b (f/r)

include x hw in
theorem power_commutes : (sigma).hom ≫ psi=psi ≫ (sigma).hom := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  have hinter := SourceMixedQuotientSchemeR8.Unitary.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b hw ss
  exact hinter.trans (congrArg (fun v : H => psi ≫ (KH v).hom)
    (Feit.SourceMixedFirstImageR8.powerElement_fixed H x))

abbrev firstImageGroup := SpecialLinearSkewStrictFamilyR8.group L (Fin n) WF b 1 1

include x in
def firstImageInclusion : firstImageGroup F L d n lam z hgraph b ⟶ G :=
  SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF (f/r) b 1 Y C0 1

include x hw in
def firstImageAutomorphism : Aut (firstImageGroup F L d n lam z hgraph b) :=
  SpecialLinearSkewProductImageR8.firstImageAutomorphism L (Fin n) p WF (f/r) b 1 Y C0 sigma sigma0
    (SourceMixedQuotientSchemeR8.Unitary.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) ss)
    (power_commutes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b hw)

include x hw in
theorem head_square :
    SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF (f/r) b 1 Y C0 1 ≫ (sigma).inv=
      (firstImageAutomorphism (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b hw).inv ≫
        SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF (f/r) b 1 Y C0 1 :=
  SpecialLinearSkewProductImageR8.head_square L (Fin n) p WF (f/r) b 1 Y C0 sigma sigma0
    (SourceMixedQuotientSchemeR8.Unitary.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) ss)
    (power_commutes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b hw)

include x in
theorem product_image (q : ℕ) :
    ((SpecialLinearSkewProductImageR8.sourceInclusion L (Fin n) p WF (f/r) b 1 Y C0 q).hom.hom.left ≫
      (SkewGroupSchemeFixedR8.skewEnd G sigma psi (q+1)).hom.hom.left).ker=
        (SpecialLinearSkewProductImageR8.targetInclusion L (Fin n) p WF (f/r) b 1 Y C0 q sigma).hom.hom.left.ker :=
  SpecialLinearSkewProductImageR8.image_kernel L (Fin n) p WF (f/r) b 1 Y C0 q sigma

theorem field_order_pos : 0<r := by
  have hp := (SourceUnitaryMixedRegularFieldImageR8.image_data F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).2.1
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,Nat.div_zero] at hp
  exact Nat.lt_irrefl _ hp

include x in
theorem exists_actual_product_image : ∃q : ℕ,r=q+1 ∧
    ((SpecialLinearSkewProductImageR8.sourceInclusion L (Fin n) p WF (f/r) b 1 Y C0 q).hom.hom.left ≫
      (SkewGroupSchemeFixedR8.skewEnd G sigma psi (q+1)).hom.hom.left).ker=
        (SpecialLinearSkewProductImageR8.targetInclusion L (Fin n) p WF (f/r) b 1 Y C0 q sigma).hom.hom.left.ker := by
  have hr := field_order_pos (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f)
  refine ⟨r-1,?_,product_image (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b (r-1)⟩
  omega

end Feit.SourceMixedFirstImageR8.Unitary

