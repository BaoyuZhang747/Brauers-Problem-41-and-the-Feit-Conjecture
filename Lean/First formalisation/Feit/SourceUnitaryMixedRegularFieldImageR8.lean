import Feit.SourceUnitaryMixedRegularFieldKernelR8

/-! Actual smaller field image of the SAME original character intersection,
with its literal regular mixed generator and retained full power defect. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryMixedRegularFieldImageR8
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

local notation "B00" => ((LL).map reg⊔Subgroup.zpowers t : Subgroup Ext)
def B1 : Subgroup Ext := BB⊓B00
def fieldImage : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f) := (BB).map pi
def fieldOnB : BB→*(UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f) := (pi).comp (BB).subtype

theorem image_data : Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)∣orderOf (pi a) ∧
    0<orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi) ∧
    (orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi))*Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)=orderOf (pi a) ∧
    fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi=Subgroup.zpowers ((pi a)^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi))) ∧
    orderOf ((pi a)^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)))=Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI := UnitaryPreferredFieldQuotientR8.field_cyclic F K hquad p f
  letI : CommGroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f) := IsCyclic.commGroup
  exact RegularCharacterFieldImageR8.image_data (standardSU F K hquad n) act chi ((LL).map reg) a t pi
    (SourceUnitaryMixedRegularFieldKernelR8.regular_killed F L p d n lam hn hLang K hquad e f z hgraph) (SourceUnitaryMixedRegularFieldKernelR8.graph_killed F L p d n lam hn hLang K hquad e f c2 hc2)

include hq in
theorem restricted_kernel : (fieldOnB F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).ker=(B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB := by
  ext x
  change pi x.val=1 ↔ (x.val∈BB ∧ x.val∈B00)
  constructor
  · intro hx
    exact ⟨x.property,(SourceUnitaryMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2).le ⟨x.property.2,hx⟩⟩
  · intro hx
    exact ((SourceUnitaryMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2).ge hx.2).2

def quotientEquiv : (BB ⧸ (fieldOnB F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).ker)≃*fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi :=
  (QuotientGroup.quotientKerEquivRange (fieldOnB F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)).trans
    (MulEquiv.subgroupCongr (by rw [fieldOnB,MonoidHom.range_comp,Subgroup.range_subtype];rfl))

theorem quotient_card : Nat.card (BB ⧸ (fieldOnB F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).ker)=Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi) :=
  Nat.card_congr (quotientEquiv F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).toEquiv

include hq in
theorem mixed_generator : ∃x : BB,∃l : LL,∃e0 : ℕ,e0≤1 ∧
    x.val=reg l.val*t^e0*a^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)) ∧
    pi x.val=(pi a)^(orderOf (pi a)/Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)) ∧
    Subgroup.zpowers (pi x.val)=fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi ∧
    orderOf (pi x.val)=Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi) ∧
    x.val^(Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi))∈B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI := UnitaryPreferredFieldQuotientR8.field_cyclic F K hquad p f
  letI : CommGroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f) := IsCyclic.commGroup
  have ht : t∈Subgroup.normalizer ((LL).map reg : Set Ext) :=
    SourceUnitaryMixedRegularIntersectionR8.words_normalize F L p d n lam hn hLang K hquad e f hq z hgraph false k c1 hc1 true 0 c2 hc2 (Subgroup.subset_closure (by simp))
  obtain ⟨x,l,hl,e0,he,heq,hpi,hgen,ho,hpow⟩ :=
    RegularCharacterFieldImageR8.mixed_generator (standardSU F K hquad n) act chi ((LL).map reg) a t pi
      (SourceUnitaryMixedRegularFieldKernelR8.regular_killed F L p d n lam hn hLang K hquad e f z hgraph) (SourceUnitaryMixedRegularFieldKernelR8.graph_killed F L p d n lam hn hLang K hquad e f c2 hc2)
      (SourceUnitaryMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2) ht (SourceUnitaryMixedRegularFieldKernelR8.graph_square F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2)
  obtain ⟨l0,hl0,hlEq⟩ := hl
  refine ⟨x,⟨l0,hl0⟩,e0,he,?_,hpi,hgen,ho,?_⟩
  · rw [hlEq]
    exact heq
  · exact ⟨(BB).pow_mem x.property _,hpow.2⟩

include hq in
theorem trivial_image (hr : Nat.card (fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)=1) : BB=B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI := UnitaryPreferredFieldQuotientR8.field_cyclic F K hquad p f
  letI : CommGroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f) := IsCyclic.commGroup
  have hh := RegularCharacterFieldImageR8.trivial_image (standardSU F K hquad n) act chi ((LL).map reg) a t pi
    (SourceUnitaryMixedRegularFieldKernelR8.regular_killed F L p d n lam hn hLang K hquad e f z hgraph) (SourceUnitaryMixedRegularFieldKernelR8.graph_killed F L p d n lam hn hLang K hquad e f c2 hc2)
    (SourceUnitaryMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2) hr
  ext x
  constructor
  · intro hx
    exact ⟨hx,(hh.le hx).2⟩
  · intro hx
    exact hx.1

end Feit.SourceUnitaryMixedRegularFieldImageR8
