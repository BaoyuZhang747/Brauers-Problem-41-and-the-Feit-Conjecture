import Feit.SourceLinearMixedRegularFieldKernelR8

/-! Actual smaller field image of the SAME original character intersection,
with its literal regular mixed generator and retained full power defect. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearMixedRegularFieldImageR8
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

local notation "B00" => ((LL).map reg⊔Subgroup.zpowers t : Subgroup Ext)
def B1 : Subgroup Ext := BB⊓B00
def fieldImage : Subgroup (F≃ₐ[ZMod p]F) := (BB).map pi
def fieldOnB : BB→*(F≃ₐ[ZMod p]F) := (pi).comp (BB).subtype

theorem image_data : Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)∣orderOf (pi a) ∧
    0<orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) ∧
    (orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi))*Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)=orderOf (pi a) ∧
    fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi=Subgroup.zpowers ((pi a)^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi))) ∧
    orderOf ((pi a)^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)))=Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) := by
  letI : CommGroup (F≃ₐ[ZMod p]F) := IsCyclic.commGroup
  exact RegularCharacterFieldImageR8.image_data (SpecialLinearGroup (Fin n) F) act chi ((LL).map reg) a t pi
    (SourceLinearMixedRegularFieldKernelR8.regular_killed F L p d n lam hn hLang z hgraph) (SourceLinearMixedRegularFieldKernelR8.graph_killed F L p d n lam hn hLang c2 hc2)


theorem restricted_kernel : (fieldOnB F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).ker=(B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB := by
  ext x
  change pi x.val=1 ↔ (x.val∈BB ∧ x.val∈B00)
  constructor
  · intro hx
    exact ⟨x.property,(SourceLinearMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2).le ⟨x.property.2,hx⟩⟩
  · intro hx
    exact ((SourceLinearMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2).ge hx.2).2

def quotientEquiv : (BB ⧸ (fieldOnB F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).ker)≃*fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi :=
  (QuotientGroup.quotientKerEquivRange (fieldOnB F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)).trans
    (MulEquiv.subgroupCongr (by rw [fieldOnB,MonoidHom.range_comp,Subgroup.range_subtype];rfl))

theorem quotient_card : Nat.card (BB ⧸ (fieldOnB F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).ker)=Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) :=
  Nat.card_congr (quotientEquiv F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).toEquiv


theorem mixed_generator : ∃x : BB,∃l : LL,∃e0 : ℕ,e0≤1 ∧
    x.val=reg l.val*t^e0*a^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)) ∧
    pi x.val=(pi a)^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)) ∧
    Subgroup.zpowers (pi x.val)=fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi ∧
    orderOf (pi x.val)=Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) ∧
    x.val^(Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi))∈B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi := by
  letI : CommGroup (F≃ₐ[ZMod p]F) := IsCyclic.commGroup
  have ht : t∈Subgroup.normalizer ((LL).map reg : Set Ext) :=
    SourceLinearMixedRegularIntersectionR8.words_normalize F L p d n lam hn hLang z hgraph false k c1 hc1 true 0 c2 hc2 (Subgroup.subset_closure (by simp))
  obtain ⟨x,l,hl,e0,he,heq,hpi,hgen,ho,hpow⟩ :=
    RegularCharacterFieldImageR8.mixed_generator (SpecialLinearGroup (Fin n) F) act chi ((LL).map reg) a t pi
      (SourceLinearMixedRegularFieldKernelR8.regular_killed F L p d n lam hn hLang z hgraph) (SourceLinearMixedRegularFieldKernelR8.graph_killed F L p d n lam hn hLang c2 hc2)
      (SourceLinearMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) ht (SourceLinearMixedRegularFieldKernelR8.graph_square F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2)
  obtain ⟨l0,hl0,hlEq⟩ := hl
  refine ⟨x,⟨l0,hl0⟩,e0,he,?_,hpi,hgen,ho,?_⟩
  · rw [hlEq]
    exact heq
  · exact ⟨(BB).pow_mem x.property _,hpow.2⟩


theorem trivial_image (hr : Nat.card (fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)=1) : BB=B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi := by
  letI : CommGroup (F≃ₐ[ZMod p]F) := IsCyclic.commGroup
  have hh := RegularCharacterFieldImageR8.trivial_image (SpecialLinearGroup (Fin n) F) act chi ((LL).map reg) a t pi
    (SourceLinearMixedRegularFieldKernelR8.regular_killed F L p d n lam hn hLang z hgraph) (SourceLinearMixedRegularFieldKernelR8.graph_killed F L p d n lam hn hLang c2 hc2)
    (SourceLinearMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) hr
  ext x
  constructor
  · intro hx
    exact ⟨hx,(hh.le hx).2⟩
  · intro hx
    exact hx.1

end Feit.SourceLinearMixedRegularFieldImageR8
