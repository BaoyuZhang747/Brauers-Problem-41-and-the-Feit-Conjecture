import Feit.SourceLinearSpecialRegularGroupsR8
import Feit.SourceLinearMixedRegularFieldKernelR8
import Feit.RegularSpecialWordRelationsR8

/-! Literal square, commutator and full field-power defects of the actual
special-left source words lie in the SAME original rational M. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpecialRegularDefectsR8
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
local notation "jj" => (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F→*GeneralLinearGroup (Fin n) F)
local notation "AA" => StandardLinearRegularActionR8.productAction F (Fin n) p
local notation "BB" => StandardLinearGraphFieldOuterR7.productAction F (Fin n) p
local notation "sq" => StandardLinearRegularActionR8.square F (Fin n) p
local notation "carrier" => RegularSpecialWordCarrierR8.carrier jj AA BB sq
private theorem regular_intersection : B0⊓(reg).range=(LL).map reg := SourceLinearMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang z hgraph false k c1 hc1 true 0 c2 hc2

private theorem field_mem : a∈B0 := by
  rw [←SourceLinearSpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang W false k c1 hc1 true 0 c2 hc2]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))

private theorem graph_mem : t∈B0 := by
  rw [←SourceLinearSpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang W false k c1 hc1 true 0 c2 hc2]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))

private theorem field_special : a∈carrier := SourceLinearSpecialRegularWordR8.sourceWord_left_special F L p d n lam hn hLang false k c1 hc1
private theorem graph_special : t∈carrier := SourceLinearSpecialRegularWordR8.sourceWord_left_special F L p d n lam hn hLang true 0 c2 hc2

include k c1 hc1 in
theorem graph_square : t^2∈(MM).map sp := by
  rw [SourceLinearRationalWeightSubgroupR6.rationalM_eq_comap F L d n lam hn hLang W]
  apply RegularSpecialWordRelationsR8.graph_square jj AA BB sq LL B0 (regular_intersection F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) t (graph_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) (graph_special F L p d n lam hn hLang c2 hc2)
  exact StandardLinearRegularPreferredR8.right_graph_square F n p _

theorem commutator : a*t*a⁻¹*t⁻¹∈(MM).map sp := by
  rw [SourceLinearRationalWeightSubgroupR6.rationalM_eq_comap F L d n lam hn hLang W]
  apply RegularSpecialWordRelationsR8.commutator jj AA BB sq LL B0 (regular_intersection F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) a t (field_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) (graph_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) (field_special F L p d n lam hn hLang k c1 hc1) (graph_special F L p d n lam hn hLang c2 hc2)
  exact StandardLinearRegularPreferredR8.right_commute F n p _ _ k

include c2 hc2 in
theorem field_power (f : ℕ) (hq : Nat.card F=p^f) (r0 : ℕ) (hr : r0∣f) (hk : k=f/r0) :
    a^r0∈(MM).map sp := by
  rw [SourceLinearRationalWeightSubgroupR6.rationalM_eq_comap F L d n lam hn hLang W]
  have hh := RegularSpecialWordRelationsR8.power_defect jj AA BB sq LL B0 (regular_intersection F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) a t (field_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) (graph_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) (field_special F L p d n lam hn hLang k c1 hc1) (graph_special F L p d n lam hn hLang c2 hc2) r0 0
  apply (by simpa only [pow_zero,inv_one,mul_one,pow_one] using hh)
  change (StandardLinearRegularWordR8.preferred F p 0 k)^r0=(right t)^0
  rw [pow_zero,hk]
  exact StandardLinearRegularPreferredR8.right_field_power F n p f hq r0 hr 1

end Feit.SourceLinearSpecialRegularDefectsR8
