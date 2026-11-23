import Feit.SourceLinearMixedRegularFieldQuotientR8
import Feit.SourceUnitaryMixedRegularFieldQuotientR8
import Feit.CyclicQuotientActionExtension

/-! The literal original B/B1 quotient: the same field generator has
its derived order and generates the whole quotient. Its retained power
is the actual element x^r, with no splitting or scalar quotient. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedQuotientGeneratorR8.Linear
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

local notation "H" => (J1).subgroupOf BB
local notation "eqv" => SourceLinearMixedRegularFieldQuotientR8.actualQuotientEquiv F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi

def quotientField : (BB ⧸ H) →* (F≃ₐ[ZMod p]F) := (Q).subtype.comp (eqv).toMonoidHom

theorem quotientField_injective : Function.Injective (quotientField F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) :=
  Subtype.val_injective.comp (eqv).injective

theorem quotientField_mk (x : BB) :
    quotientField F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi (QuotientGroup.mk' H x)=pi x.val := rfl

theorem quotient_order (x : BB) :
    orderOf (QuotientGroup.mk' H x)=orderOf (pi x.val) := by
  have hh := orderOf_injective (quotientField F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) (quotientField_injective F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) (QuotientGroup.mk' H x)
  rw [quotientField_mk] at hh
  exact hh.symm

theorem quotient_generates (x : BB) (hx : Subgroup.zpowers (pi x.val)=Q) :
    Subgroup.zpowers (QuotientGroup.mk' H x)=⊤ := by
  apply top_unique
  intro q _
  have hq0 : quotientField F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi q∈Subgroup.zpowers (pi x.val) := by
    rw [hx]
    exact ((eqv) q).property
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hq0
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨i,(quotientField_injective F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) ?_⟩
  rw [map_zpow,quotientField_mk]
  exact hi

theorem powerElement_value (x : BB) (hx : orderOf (pi x.val)=Nat.card Q) :
    ((CyclicQuotientActionExtension.powerElement H x).val).val=x.val^(Nat.card Q) := by
  change x.val^orderOf (QuotientGroup.mk' H x)=x.val^(Nat.card Q)
  rw [quotient_order,hx]

end Feit.SourceMixedQuotientGeneratorR8.Linear

namespace Feit.SourceMixedQuotientGeneratorR8.Unitary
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

local notation "H" => (J1).subgroupOf BB
local notation "eqv" => SourceUnitaryMixedRegularFieldQuotientR8.actualQuotientEquiv F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi

def quotientField :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    (BB ⧸ H) →* (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  exact (Q).subtype.comp (eqv).toMonoidHom

theorem quotientField_injective :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    Function.Injective (quotientField F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  exact Subtype.val_injective.comp (eqv).injective

theorem quotientField_mk (x : BB) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    quotientField F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi (QuotientGroup.mk' H x)=pi x.val := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  rfl

theorem quotient_order (x : BB) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    orderOf (QuotientGroup.mk' H x)=orderOf (pi x.val) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  have hh := orderOf_injective (quotientField F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi) (quotientField_injective F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi) (QuotientGroup.mk' H x)
  rw [quotientField_mk] at hh
  exact hh.symm

theorem quotient_generates (x : BB) (hx : Subgroup.zpowers (pi x.val)=Q) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    Subgroup.zpowers (QuotientGroup.mk' H x)=⊤ := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  apply top_unique
  intro q _
  have hq0 : quotientField F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi q∈Subgroup.zpowers (pi x.val) := by
    rw [hx]
    exact ((eqv) q).property
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hq0
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨i,(quotientField_injective F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi) ?_⟩
  rw [map_zpow,quotientField_mk]
  exact hi

theorem powerElement_value (x : BB) (hx : orderOf (pi x.val)=Nat.card Q) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ((CyclicQuotientActionExtension.powerElement H x).val).val=x.val^(Nat.card Q) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  change x.val^orderOf (QuotientGroup.mk' H x)=x.val^(Nat.card Q)
  rw [quotient_order F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi x,hx]

end Feit.SourceMixedQuotientGeneratorR8.Unitary
