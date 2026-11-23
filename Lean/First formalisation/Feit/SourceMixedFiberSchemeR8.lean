import Feit.SourceMixedQuotientSchemeR8
import Feit.SpecialLinearSchemeInnerTranslationR8
import Feit.StandardSpecialSchemeCoordinatesR8
import Feit.SourceB00SchemeKernelR8
import Feit.SourceLinearRegularCentralizerR8
import Feit.SourceUnitaryRegularCentralizerR8

/-! Literal source intersection and scalar data for the nonsplit Lang
fibre action. The original special group and the entire scalar centralizer
lie in the actual field kernel H. Their scheme actions are respectively
the same-matrix inner translation and the identity over every algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedFiberSchemeR8.Linear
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

variable (k : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang
local notation "t" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
local notation "pi" => StandardLinearRegularPreferredR8.fieldProjection F n p
local notation "right" => StandardLinearRegularPreferredR8.right F n p
local notation "field" => MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)

local notation "act" => StandardLinearRegularExtensionR8.action F n p
variable (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t

local notation "H" => (SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB
local notation "inc" => SourceMixedQuotientSchemeR8.Linear.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
theorem special_intersection_le : (sp).range.subgroupOf BB ≤ H := by
  intro x hx
  rw [←SourceLinearMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi]
  change pi ((BB).subtype x)=1
  obtain ⟨g,hg⟩ := hx
  rw [←hg]
  rfl
def specialIntoH (g : SpecialLinearGroup (Fin n) F) (hg : sp g∈BB) : H :=
  ⟨⟨sp g,hg⟩,special_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi ⟨g,rfl⟩⟩

local notation "liftSpecial" => specialIntoH F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi

theorem special_action (g : SpecialLinearGroup (Fin n) F) (hg : sp g∈BB) :
    KH (liftSpecial g hg)=SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g)) := by
  change SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 (inc (liftSpecial g hg))=_
  rw [SourceB00SchemeActionR8.Linear.action_element]
  change SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n)
    (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g))*
      SpecialLinearInnerGraphSchemeR8.graphHom L (Fin n) 1=_
  rw [map_one,mul_one]

variable (f : ℕ) (hq : Nat.card F=p^f)

theorem special_translation (g : SpecialLinearGroup (Fin n) F) (hg : sp g∈BB) :
    (KH (liftSpecial g hg)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate L G
        (StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq g)
        (StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq g) := by
  rw [special_action,StandardSpecialSchemeCoordinatesR8.Linear.embedding_point]
  have he : unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g)=
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap F L) g) :=
    (SpecialLinearConjugateCoordinatesR7.toGL_map (Fin n) F (algebraMap F L) g).symm
  rw [he]
  exact SpecialLinearSchemeInnerTranslationR8.inner_translation L (Fin n)
    (SpecialLinearGroup.map (algebraMap F L) g)

theorem scalar_intersection_le :
    (StandardLinearRegularExtensionR8.scalars F n p).subgroupOf BB ≤ H := by
  intro x hx
  rw [←SourceLinearMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi]
  change pi ((BB).subtype x)=1
  obtain ⟨c,hc⟩ := hx
  rw [←hc]
  rfl

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n)

include hKL hn3 in
theorem centralizer_scalar (x : BB)
    (hx : x.val∈Subgroup.centralizer ((sp).range : Set Ext)) :
    x.val∈StandardLinearRegularExtensionR8.scalars F n p := by
  apply (SetLike.ext_iff.mp (SourceLinearRegularCentralizerR8.centralizer_inter_A
    F n p hKL hn3 chi a t) x.val).mp
  refine ⟨hx,x.property.1,?_⟩
  exact (sup_le (le_trans (Subgroup.map_le_range _ _) le_sup_left) le_sup_right) x.property.2

include hKL hn3 in
theorem centralizer_intersection_le :
    (Subgroup.centralizer ((sp).range : Set Ext)).subgroupOf BB ≤ H := by
  intro x hx
  exact scalar_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi
    (centralizer_scalar F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hKL hn3 x hx)

include hKL hn3 in
theorem scalar_action (x : H)
    (hx : x.val.val∈StandardLinearRegularExtensionR8.scalars F n p) : KH x=1 := by
  change inc x∈(SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2).ker
  rw [SourceB00SchemeKernelR8.Linear.action_kernel F L p d n lam hn hLang W c2 hc2 hKL hn3]
  exact hx

include hKL hn3 in
theorem centralizer_action (x : H)
    (hx : x.val.val∈Subgroup.centralizer ((sp).range : Set Ext)) : KH x=1 := by
  exact scalar_action F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hKL hn3 x
    (centralizer_scalar F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hKL hn3 x.val hx)

end Feit.SourceMixedFiberSchemeR8.Linear

namespace Feit.SourceMixedFiberSchemeR8.Unitary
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

variable (k : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f
local notation "t" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p a t
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p
variable (chi : Irr (standardSU F K hquad n))
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t

local notation "H" => (SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB
local notation "inc" => SourceMixedQuotientSchemeR8.Unitary.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
include hq in
theorem special_intersection_le : (sp).range.subgroupOf BB ≤ H := by
  intro x hx
  rw [←SourceUnitaryMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi]
  change pi ((BB).subtype x)=1
  obtain ⟨g,hg⟩ := hx
  rw [←hg]
  change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f 1=1
  exact map_one _
include hq in
def specialIntoH (g : standardSU F K hquad n) (hg : sp g∈BB) : H :=
  ⟨⟨sp g,hg⟩,special_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi ⟨g,rfl⟩⟩

local notation "liftSpecial" => specialIntoH F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi

theorem special_action (g : standardSU F K hquad n) (hg : sp g∈BB) :
    KH (liftSpecial g hg)=SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding e.toRingHom g.val) := by
  let v := SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq (inc (liftSpecial g hg))
  have hv : v.val.right=1 := rfl
  have he := StandardKernelSchemeActionR8.Unitary.action_element F K L hquad n p f hq e.toRingHom v
  rw [StandardKernelSchemeActionR8.Unitary.sign_apply,hv,if_pos rfl,map_one,mul_one] at he
  exact he

theorem special_translation (g : standardSU F K hquad n) (hg : sp g∈BB) :
    (KH (liftSpecial g hg)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate L G
        (StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq g)
        (StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq g) := by
  rw [special_action,StandardSpecialSchemeCoordinatesR8.Unitary.embedding_point]
  let gK : SpecialLinearGroup (Fin n) K :=
    ⟨g.val.val,((mem_standardSU F K hquad n g.val).mp g.property).2⟩
  have hgK : SpecialLinearGroup.toGL gK=g.val := by apply Units.ext; rfl
  have he : unitEmbedding e.toRingHom g.val=
      SpecialLinearGroup.toGL (SpecialLinearGroup.map e.toRingHom gK) := by
    rw [←hgK]
    exact (SpecialLinearConjugateCoordinatesR7.toGL_map (Fin n) K e.toRingHom gK).symm
  rw [he]
  exact SpecialLinearSchemeInnerTranslationR8.inner_translation L (Fin n)
    (SpecialLinearGroup.map e.toRingHom gK)

include hq in
theorem scalar_intersection_le :
    (StandardUnitaryRegularExtensionR8.scalars F K hquad n p).subgroupOf BB ≤ H := by
  intro x hx
  rw [←SourceUnitaryMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi]
  change pi ((BB).subtype x)=1
  obtain ⟨c,hc⟩ := hx
  rw [←hc]
  change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f 1=1
  exact map_one _

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n)

include hKL hn3 in
theorem centralizer_scalar (x : BB)
    (hx : x.val∈Subgroup.centralizer ((sp).range : Set Ext)) :
    x.val∈StandardUnitaryRegularExtensionR8.scalars F K hquad n p := by
  apply (SetLike.ext_iff.mp (SourceUnitaryRegularCentralizerR8.centralizer_inter_A
    (F:=F) (K:=K) (hquad:=hquad) (n:=n) (p:=p) hKL hn3 chi a t) x.val).mp
  refine ⟨hx,x.property.1,?_⟩
  exact (sup_le (le_trans (Subgroup.map_le_range _ _) le_sup_left) le_sup_right) x.property.2

include hKL hn3 hq in
theorem centralizer_intersection_le :
    (Subgroup.centralizer ((sp).range : Set Ext)).subgroupOf BB ≤ H := by
  intro x hx
  exact scalar_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    (centralizer_scalar F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi hKL hn3 x hx)

include hKL hn3 in
theorem scalar_action (x : H)
    (hx : x.val.val∈StandardUnitaryRegularExtensionR8.scalars F K hquad n p) : KH x=1 := by
  change inc x∈(SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq).ker
  rw [SourceB00SchemeKernelR8.Unitary.action_kernel F L p d n lam hn hLang K hquad e f W c2 hc2 hq hKL hn3]
  exact hx

include hKL hn3 in
theorem centralizer_action (x : H)
    (hx : x.val.val∈Subgroup.centralizer ((sp).range : Set Ext)) : KH x=1 := by
  exact scalar_action F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi hKL hn3 x
    (centralizer_scalar F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi hKL hn3 x.val hx)

end Feit.SourceMixedFiberSchemeR8.Unitary
