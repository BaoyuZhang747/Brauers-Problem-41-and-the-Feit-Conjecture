import Feit.SourceUnitarySpecialRegularGroupsR8
import Feit.SourceUnitaryMixedRegularFieldKernelR8
import Feit.RegularSpecialWordRelationsR8

/-! Literal square, commutator and full field-power defects of the actual
special-left source words lie in the SAME original rational M. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitarySpecialRegularDefectsR8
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
local notation "jj" => (toGU F K hquad n)
local notation "AA" => StandardUnitaryRegularActionR8.regularAction F K hquad n p
local notation "BB" => StandardUnitaryRegularActionR8.specialAction F K hquad n p
local notation "sq" => StandardUnitaryRegularActionR8.square F K hquad n p
local notation "carrier" => RegularSpecialWordCarrierR8.carrier jj AA BB sq
include hq in
private theorem regular_intersection : B0⊓(reg).range=(LL).map reg := SourceUnitaryMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang K hquad e f hq z hgraph false k c1 hc1 true 0 c2 hc2

private theorem field_mem : a∈B0 := by
  rw [←SourceUnitarySpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang K hquad e f W false k c1 hc1 true 0 c2 hc2]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))

private theorem graph_mem : t∈B0 := by
  rw [←SourceUnitarySpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang K hquad e f W false k c1 hc1 true 0 c2 hc2]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))

private theorem field_special : a∈carrier := SourceUnitarySpecialRegularWordR8.sourceWord_left_special F L p d n lam hn hLang K hquad e f false k c1 hc1
private theorem graph_special : t∈carrier := SourceUnitarySpecialRegularWordR8.sourceWord_left_special F L p d n lam hn hLang K hquad e f true 0 c2 hc2

include hq k c1 hc1 in
theorem graph_square : t^2∈(MM).map sp := by
  rw [SourceUnitaryRationalSubgroupR6.rationalM_eq_comap F L d n lam hn hLang K hquad e W]
  apply RegularSpecialWordRelationsR8.graph_square jj AA BB sq LL B0 (regular_intersection F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2) t (graph_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2) (graph_special F L p d n lam hn hLang K hquad e f c2 hc2)
  exact UnitaryRegularRightArithmeticR8.right_graph_square F K hquad n p f hq _

include hq in
theorem commutator : a*t*a⁻¹*t⁻¹∈(MM).map sp := by
  rw [SourceUnitaryRationalSubgroupR6.rationalM_eq_comap F L d n lam hn hLang K hquad e W]
  apply RegularSpecialWordRelationsR8.commutator jj AA BB sq LL B0 (regular_intersection F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2) a t (field_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2) (graph_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2) (field_special F L p d n lam hn hLang K hquad e f k c1 hc1) (graph_special F L p d n lam hn hLang K hquad e f c2 hc2)
  exact UnitaryRegularRightArithmeticR8.right_commute F K hquad n p a t

include hq in
theorem field_power (r0 : ℕ) (hr : r0∣f) (hk : k=f/r0) :
    a^r0*t⁻¹∈(MM).map sp := by
  rw [SourceUnitaryRationalSubgroupR6.rationalM_eq_comap F L d n lam hn hLang K hquad e W]
  have hh := RegularSpecialWordRelationsR8.power_defect jj AA BB sq LL B0 (regular_intersection F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2) a t (field_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2) (graph_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2) (field_special F L p d n lam hn hLang K hquad e f k c1 hc1) (graph_special F L p d n lam hn hLang K hquad e f c2 hc2) r0 1
  apply (by simpa only [pow_zero,inv_one,mul_one,pow_one] using hh)
  change (StandardUnitaryRegularWordR8.preferred F K hquad p f 0 k)^r0=(right t)^1
  rw [pow_one]
  change (StandardUnitaryRegularWordR8.preferred F K hquad p f 0 k)^r0=
    StandardUnitaryRegularWordR8.preferred F K hquad p f 1 0
  rw [hk]
  exact UnitaryRegularRightArithmeticR8.right_root_power F K hquad n p f 1 1 r0 hr

end Feit.SourceUnitarySpecialRegularDefectsR8
