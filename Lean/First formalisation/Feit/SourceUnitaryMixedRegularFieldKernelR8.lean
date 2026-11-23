import Feit.SourceUnitaryMixedRegularIntersectionR8
import Feit.UnitaryRegularRightArithmeticR8
import Feit.RegularFieldKernelR8
import Feit.RegularCharacterFieldImageR8

/-! SAME original GU all-pair B00 is the actual preferred-field kernel;
full corrected graph squares remain explicit elements of the regular L. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryMixedRegularFieldKernelR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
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

private theorem right_kernel : (right).ker=(reg).range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

private theorem graph_kernel : (field).ker=Subgroup.zpowers (right t) := by
  change (field).ker=Subgroup.zpowers ((UnitaryPreferredFieldQuotientR8.prime F K hquad p^f)^1*UnitaryPreferredFieldQuotientR8.prime F K hquad p^0)
  rw [pow_one,pow_zero,mul_one]
  exact UnitaryPreferredFieldQuotientR8.quotient_kernel F K hquad p f

private theorem graph_mem : t∈B0 :=
  Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))

include hq in
theorem field_kernel : B0⊓(pi).ker=(LL).map reg⊔Subgroup.zpowers t :=
  RegularFieldKernelR8.field_kernel reg LL B0 right field t
    (right_kernel (F:=F) (K:=K) (hquad:=hquad) (n:=n) (p:=p)) (SourceUnitaryMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang K hquad e f hq z hgraph false k c1 hc1 true 0 c2 hc2)
    (graph_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2) (graph_kernel F L p d n lam hn hLang K hquad e f c2 hc2)

include hq k c1 hc1 in
theorem graph_square : t^2∈(LL).map reg :=
  RegularFieldKernelR8.graph_square reg LL B0 right t
    (right_kernel (F:=F) (K:=K) (hquad:=hquad) (n:=n) (p:=p)) (SourceUnitaryMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang K hquad e f hq z hgraph false k c1 hc1 true 0 c2 hc2)
    (graph_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2)
    (UnitaryRegularRightArithmeticR8.right_graph_square F K hquad n p f hq (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true 0 c2 hc2 hLang K hquad e))

include hq in
theorem field_normalizes (x : B0) :
    x.val∈Subgroup.normalizer (((LL).map reg⊔Subgroup.zpowers t : Subgroup Ext):Set Ext) :=
  RegularFieldKernelR8.normalizes_field_kernel reg LL B0 right field t
    (right_kernel (F:=F) (K:=K) (hquad:=hquad) (n:=n) (p:=p)) (SourceUnitaryMixedRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang K hquad e f hq z hgraph false k c1 hc1 true 0 c2 hc2)
    (graph_mem F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2) (graph_kernel F L p d n lam hn hLang K hquad e f c2 hc2) x.val x.property

theorem regular_killed : (LL).map reg≤(pi).ker := by
  rintro _ ⟨g,hg,rfl⟩
  change field (right (reg g))=1
  change field 1=1
  exact map_one _

theorem graph_killed : pi t=1 := by
  change field ((UnitaryPreferredFieldQuotientR8.prime F K hquad p^f)^1*UnitaryPreferredFieldQuotientR8.prime F K hquad p^0)=1
  rw [pow_one,pow_zero,mul_one]
  exact UnitaryPreferredFieldQuotientR8.quotient_graph F K hquad p f

theorem image : (B0).map pi=Subgroup.zpowers (pi a) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI := UnitaryPreferredFieldQuotientR8.field_cyclic F K hquad p f
  letI : CommGroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f) := IsCyclic.commGroup
  exact RegularCharacterFieldImageR8.group0_image ((LL).map reg) a t pi
    (regular_killed F L p d n lam hn hLang K hquad e f z hgraph) (graph_killed F L p d n lam hn hLang K hquad e f c2 hc2)

end Feit.SourceUnitaryMixedRegularFieldKernelR8
