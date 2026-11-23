import Feit.SourceLinearPrimePowerSchemeR8
import Feit.SourceUnitaryPrimePowerSchemeR8
import Feit.StandardRegularPrimeIntertwiningR8
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Actual nonsplit source data: the SAME field word normalizes B00,
its conjugation power is inner by the SAME sigma element, and every B00
scheme action intertwines with the polynomial word. No finite-point
faithfulness or separate algebraic lift is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

namespace Feit.SourcePrimeSkewSchemeR8.Linear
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
local notation "oldA" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang
local notation "oldT" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p oldA oldT
local notation "pi" => StandardLinearRegularPreferredR8.fieldProjection F n p
local notation "right" => StandardLinearRegularPreferredR8.right F n p
local notation "field" => MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)

local notation "a" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang false k c1 hc1
local notation "t" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang true 0 c2 hc2
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c2 hc2
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
variable (f : ℕ) (hq : Nat.card F=p^f)

theorem subgroup_eq_old : B00=(LL).map reg⊔Subgroup.zpowers oldT := by
  change (LL).map reg⊔Subgroup.zpowers t=_
  rw [SourceLinearSpecialRegularWordR8.sourceWord_eq_regular]
  exact LeftCentralizerRationalizationR7.join_zpowers_left _ _ _
    ⟨_,SourceLinearSpecialRegularWordR8.correction_mem F L p d n lam hn hLang true 0 c2 hc2 W,rfl⟩

theorem field_normalizes : a∈Subgroup.normalizer (B00 : Set Ext) := by
  have ha : a∈B0 := by
    rw [←SourceLinearSpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang W false k c1 hc1 true 0 c2 hc2]
    exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have hh := SourceLinearMixedRegularFieldKernelR8.field_normalizes F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 ⟨a,ha⟩
  rw [←subgroup_eq_old F L p d n lam hn hLang z hgraph c2 hc2] at hh
  exact hh

def conjugateAction : MulAut B00 := (B00).normalizerMonoidHom ⟨a,field_normalizes F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2⟩

theorem conjugateAction_val (x : B00) :
    (conjugateAction F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 x).val=a*x.val*a⁻¹ := rfl

theorem intertwines (x : B00) :
    (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 x).hom ≫ SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang false k c1 hc1=
    SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang false k c1 hc1 ≫
      (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 (conjugateAction F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 x)).hom := by
  exact StandardRegularPrimeIntertwiningR8.Linear.intertwines_kernel F L n p (a).left false k (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 x)

variable (r : ℕ) (hr : r∣f) (hk : k=f/r)

local notation "ss" => SourceLinearPrimePowerSchemeR8.sigmaElement F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 f hq r hr hk

theorem conjugateAction_power : (conjugateAction F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2)^r=MulAut.conj ss := by
  change ((B00).normalizerMonoidHom ⟨a,field_normalizes F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2⟩)^r=_
  rw [←map_pow]
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem conjugateAction_sigma : conjugateAction F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 ss=ss := by
  apply Subtype.ext
  change a*a^r*a⁻¹=a^r
  rw [←pow_succ',pow_succ,mul_inv_cancel_right]

theorem psi_sigma_commutes :
    SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang false k c1 hc1 ≫ (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 ss).hom=
    (SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2 ss).hom ≫ SourceLinearPrimeSchemeR8.psi F L p d n lam hn hLang false k c1 hc1 := by
  have hh := intertwines F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 ss
  rw [conjugateAction_sigma] at hh
  exact hh.symm

include hq hr hk in
theorem coefficient_positive : 0<k := by
  have hf : 0<f := by
    by_contra hf
    have hzero : f=0 := by omega
    have hh : 1<Nat.card F := Finite.one_lt_card
    rw [hq,hzero,pow_zero] at hh
    omega
  have he : k*r=f := by rw [hk];exact Nat.div_mul_cancel hr
  by_contra hh
  have hk0 : k=0 := by omega
  rw [hk0,Nat.zero_mul] at he
  omega

end Feit.SourcePrimeSkewSchemeR8.Linear

namespace Feit.SourcePrimeSkewSchemeR8.Unitary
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
local notation "oldA" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f
local notation "oldT" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p oldA oldT
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "a" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f false k c1 hc1
local notation "t" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f true 0 c2 hc2
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f W c2 hc2
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)

theorem subgroup_eq_old : B00=(LL).map reg⊔Subgroup.zpowers oldT := by
  change (LL).map reg⊔Subgroup.zpowers t=_
  rw [SourceUnitarySpecialRegularWordR8.sourceWord_eq_regular]
  exact LeftCentralizerRationalizationR7.join_zpowers_left _ _ _
    ⟨_,SourceUnitarySpecialRegularWordR8.correction_mem F L p d n lam hn hLang K hquad e true 0 c2 hc2 W,rfl⟩

include hq in
theorem field_normalizes : a∈Subgroup.normalizer (B00 : Set Ext) := by
  have ha : a∈B0 := by
    rw [←SourceUnitarySpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang K hquad e f W false k c1 hc1 true 0 c2 hc2]
    exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have hh := SourceUnitaryMixedRegularFieldKernelR8.field_normalizes F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 ⟨a,ha⟩
  rw [←subgroup_eq_old F L p d n lam hn hLang K hquad e f z hgraph c2 hc2] at hh
  exact hh

def conjugateAction : MulAut B00 := (B00).normalizerMonoidHom ⟨a,field_normalizes F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2⟩

theorem conjugateAction_val (x : B00) :
    (conjugateAction F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 x).val=a*x.val*a⁻¹ := rfl

theorem intertwines (x : B00) :
    (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq x).hom ≫ SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f false k c1 hc1=
    SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f false k c1 hc1 ≫
      (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq (conjugateAction F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 x)).hom := by
  exact StandardRegularPrimeIntertwiningR8.Unitary.intertwines_kernel F K L hquad n p e f hq (a).left false k (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq x)

variable (r : ℕ) (hr : r∣f) (hk : k=f/r)

local notation "ss" => SourceUnitaryPrimePowerSchemeR8.sigmaElement F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 r hr hk

theorem conjugateAction_power : (conjugateAction F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2)^r=MulAut.conj ss := by
  change ((B00).normalizerMonoidHom ⟨a,field_normalizes F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2⟩)^r=_
  rw [←map_pow]
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rfl

theorem conjugateAction_sigma : conjugateAction F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 ss=ss := by
  apply Subtype.ext
  change a*a^r*a⁻¹=a^r
  rw [←pow_succ',pow_succ,mul_inv_cancel_right]

theorem psi_sigma_commutes :
    SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f false k c1 hc1 ≫ (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq ss).hom=
    (SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq ss).hom ≫ SourceUnitaryPrimeSchemeR8.psi F L p d n lam hn hLang K hquad e f false k c1 hc1 := by
  have hh := intertwines F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 ss
  rw [conjugateAction_sigma] at hh
  exact hh.symm

include hq hr hk in
theorem coefficient_positive : 0<k := by
  have hf : 0<f := by
    by_contra hf
    have hzero : f=0 := by omega
    have hh : 1<Nat.card F := Finite.one_lt_card
    rw [hq,hzero,pow_zero] at hh
    omega
  have he : k*r=f := by rw [hk];exact Nat.div_mul_cancel hr
  by_contra hh
  have hk0 : k=0 := by omega
  rw [hk0,Nat.zero_mul] at he
  omega

end Feit.SourcePrimeSkewSchemeR8.Unitary
