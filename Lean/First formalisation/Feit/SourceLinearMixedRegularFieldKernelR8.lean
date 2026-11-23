import Feit.SourceLinearMixedRegularIntersectionR8
import Feit.StandardLinearRegularPreferredR8
import Feit.RegularFieldKernelR8
import Feit.RegularCharacterFieldImageR8

/-! Actual original all-pair regular B00 is the graph kernel of the genuine
field projection. Full lift square and normalization are derived from the
right action and the proved SAME-source regular intersection. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearMixedRegularFieldKernelR8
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

private theorem right_kernel : (right).ker=(reg).range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

private theorem graph_kernel : (field).ker=Subgroup.zpowers (right t) := by
  ext q
  change q.2=1 ↔q∈Subgroup.zpowers (StandardLinearRegularWordR8.preferred F p 1 0)
  exact StandardLinearRegularPreferredR8.field_kernel F n p (SemidirectProduct.inr q)

private theorem graph_mem : t∈B0 :=
  Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))

theorem field_kernel : B0⊓(pi).ker=(LL).map reg⊔Subgroup.zpowers t :=
  RegularFieldKernelR8.field_kernel reg LL B0 right field t
    (right_kernel (F:=F) (n:=n) (p:=p)) (SourceLinearMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang z hgraph false k c1 hc1 true 0 c2 hc2)
    (graph_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) (graph_kernel F L p d n lam hn hLang c2 hc2)

include k c1 hc1 in
theorem graph_square : t^2∈(LL).map reg :=
  RegularFieldKernelR8.graph_square reg LL B0 right t
    (right_kernel (F:=F) (n:=n) (p:=p)) (SourceLinearMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang z hgraph false k c1 hc1 true 0 c2 hc2)
    (graph_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2)
    (StandardLinearRegularPreferredR8.right_graph_square F n p (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn true 0 c2 hc2 hLang))

theorem field_normalizes (x : B0) :
    x.val∈Subgroup.normalizer (((LL).map reg⊔Subgroup.zpowers t : Subgroup Ext):Set Ext) :=
  RegularFieldKernelR8.normalizes_field_kernel reg LL B0 right field t
    (right_kernel (F:=F) (n:=n) (p:=p)) (SourceLinearMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang z hgraph false k c1 hc1 true 0 c2 hc2)
    (graph_mem F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2) (graph_kernel F L p d n lam hn hLang c2 hc2) x.val x.property

theorem regular_killed : (LL).map reg≤(pi).ker := by
  rintro _ ⟨g,hg,rfl⟩
  change pi (reg g)=1
  change (right (reg g)).2=1
  rw [StandardLinearRegularPreferredR8.right_regular]
  rfl

theorem graph_killed : pi t=1 := by
  change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^0=1
  exact pow_zero _

theorem image : (B0).map pi=Subgroup.zpowers (pi a) := by
  letI : CommGroup (F≃ₐ[ZMod p]F) := IsCyclic.commGroup
  exact RegularCharacterFieldImageR8.group0_image ((LL).map reg) a t pi
    (regular_killed F L p d n lam hn hLang z hgraph) (graph_killed F L p d n lam hn hLang c2 hc2)

end Feit.SourceLinearMixedRegularFieldKernelR8
