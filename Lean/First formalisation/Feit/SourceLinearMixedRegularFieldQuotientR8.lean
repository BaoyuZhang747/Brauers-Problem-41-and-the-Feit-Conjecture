import Feit.SourceLinearMixedRegularFieldImageR8

/-! The literal B/B1 quotient of the original character intersection,
with derived normality and exact isomorphism to its smaller field image. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearMixedRegularFieldQuotientR8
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

local notation "J1" => SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi
local notation "Q" => SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi
local notation "ff" => SourceLinearMixedRegularFieldImageR8.fieldOnB F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi

instance B1_normal : ((J1).subgroupOf BB).Normal := by
  rw [←SourceLinearMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi]
  infer_instance

def actualQuotientEquiv : (BB ⧸ (J1).subgroupOf BB)≃*Q :=
  (QuotientGroup.quotientMulEquivOfEq (SourceLinearMixedRegularFieldImageR8.restricted_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).symm).trans
    (SourceLinearMixedRegularFieldImageR8.quotientEquiv F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi)

theorem actual_quotient_card : Nat.card (BB ⧸ (J1).subgroupOf BB)=Nat.card Q :=
  Nat.card_congr (actualQuotientEquiv F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).toEquiv

theorem B1_le : J1≤BB := inf_le_left

theorem B1_field_kernel : J1=BB⊓(pi).ker := by
  ext x
  change (x∈BB ∧ x∈(LL).map reg⊔Subgroup.zpowers t) ↔ (x∈BB ∧ pi x=1)
  constructor
  · intro hx
    exact ⟨hx.1,((SourceLinearMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2).ge hx.2).2⟩
  · intro hx
    exact ⟨hx.1,(SourceLinearMixedRegularFieldKernelR8.field_kernel F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2).le ⟨hx.1.2,hx.2⟩⟩

theorem trivial_quotient (hr : Nat.card Q=1) : BB=J1 :=
  SourceLinearMixedRegularFieldImageR8.trivial_image F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hr

end Feit.SourceLinearMixedRegularFieldQuotientR8
