import Feit.SourceUnitaryMixedRegularFieldImageR8
import Feit.StandardUnitaryGraphPresentArithmeticR7

/-! Actual smaller field image of the SAME original character intersection,
with its literal regular mixed generator and retained full power defect. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryMixedOriginalFieldOrderR8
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

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)
variable (k : ℕ)
variable (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : Ext)
local notation "t" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : Ext)
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p a t
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t

local notation "Q" => (SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))
local notation "J1" => SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi
include hq hKL hPerfect hSimple hn3 hgraphE in
theorem root_order (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) : orderOf (pi a)=r0 := by
  rw [SourceUnitaryRegularSourceWordR8.sourceWord,UnitaryRegularRightArithmeticR8.fieldProjection_word,hk]
  have hd : r0∣f :=
    (StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic F K hquad n p hKL hn3 f hq chi hgraphE).2.1
  have hh := UnitaryRegularRightArithmeticR8.projected_root_order F K hquad n p f hq 1 r0 hd
  rw [UnitaryRegularRightArithmeticR8.fieldProjection_word] at hh
  exact hh

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem smaller_image (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) : Nat.card Q∣r0 ∧ 0<r0/Nat.card Q ∧
    (r0/Nat.card Q)*Nat.card Q=r0 ∧
    Q=Subgroup.zpowers ((pi a)^(r0/Nat.card Q)) ∧
    orderOf ((pi a)^(r0/Nat.card Q))=Nat.card Q := by
  have hh := SourceUnitaryMixedRegularFieldImageR8.image_data F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi
  rw [root_order (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (hgraphE:=hgraphE) (k:=k) (hk:=hk) (c1:=c1) (hc1:=hc1)] at hh
  exact hh

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem original_mixed_generator (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) : ∃x : BB,∃l : LL,∃e0 : ℕ,e0≤1 ∧
    x.val=reg l.val*t^e0*a^(r0/Nat.card Q) ∧
    pi x.val=(pi a)^(r0/Nat.card Q) ∧
    Subgroup.zpowers (pi x.val)=Q ∧ orderOf (pi x.val)=Nat.card Q ∧
    x.val^(Nat.card Q)∈J1 := by
  have hh := SourceUnitaryMixedRegularFieldImageR8.mixed_generator F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  rw [root_order (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (hgraphE:=hgraphE) (k:=k) (hk:=hk) (c1:=c1) (hc1:=hc1)] at hh
  exact hh

end Feit.SourceUnitaryMixedOriginalFieldOrderR8
