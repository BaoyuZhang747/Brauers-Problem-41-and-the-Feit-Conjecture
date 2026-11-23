import Feit.SourceUnitaryMixedRegularFieldImageR8

/-! The literal B/B1 quotient of the original character intersection,
with derived normality and exact isomorphism to its smaller field image. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryMixedRegularFieldQuotientR8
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

local notation "J1" => SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi
local notation "Q" => SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi
local notation "ff" => SourceUnitaryMixedRegularFieldImageR8.fieldOnB F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi

include hq in
theorem B1_normal : ((J1).subgroupOf BB).Normal := by
  rw [←SourceUnitaryMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi]
  infer_instance

include hq in
def actualQuotientEquiv :
    letI := B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    (BB ⧸ (J1).subgroupOf BB)≃*Q := by
  letI := B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  exact (QuotientGroup.quotientMulEquivOfEq (SourceUnitaryMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi).symm).trans
    (SourceUnitaryMixedRegularFieldImageR8.quotientEquiv F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi)

include hq in
theorem actual_quotient_card : Nat.card (BB ⧸ (J1).subgroupOf BB)=Nat.card Q := by
  letI := B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  exact Nat.card_congr (actualQuotientEquiv F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi).toEquiv

theorem B1_le : J1≤BB := inf_le_left

include hq in
theorem B1_field_kernel : J1=BB⊓(pi).ker := by
  ext x
  change (x∈BB ∧ x∈(LL).map reg⊔Subgroup.zpowers t) ↔ (x∈BB ∧ pi x=1)
  constructor
  · intro hx
    exact ⟨hx.1,((SourceUnitaryMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2).ge hx.2).2⟩
  · intro hx
    exact ⟨hx.1,(SourceUnitaryMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2).le ⟨hx.1.2,hx.2⟩⟩

include hq in
theorem trivial_quotient (hr : Nat.card Q=1) : BB=J1 :=
  SourceUnitaryMixedRegularFieldImageR8.trivial_image F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi hr

end Feit.SourceUnitaryMixedRegularFieldQuotientR8
