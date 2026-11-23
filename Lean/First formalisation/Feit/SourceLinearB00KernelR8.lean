import Feit.SourceLinearB00AlgebraicActionR8
import Feit.StandardKernelAlgebraicFaithfulnessR8
import Feit.RegularWordReplacementR8

/-! The SAME source B00 is unchanged by the chosen special-left replacement.
Its literal algebraic matrix action has precisely the full scalar kernel,
so the actual quotient acts faithfully. No scheme action is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearB00KernelR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang

open FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
variable (w : Index L (scalarFrobenius F L) d n lam→ℤ)
  (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "t" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang true 0 c hc
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p

local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang w c hc
local notation "oldT" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c hc hLang

theorem subgroup_eq_old : B00=(LL).map reg⊔Subgroup.zpowers oldT := by
  change (LL).map reg⊔Subgroup.zpowers t=_
  rw [SourceLinearSpecialRegularWordR8.sourceWord_eq_regular]
  exact LeftCentralizerRationalizationR7.join_zpowers_left _ _ _ ⟨_,SourceLinearSpecialRegularWordR8.correction_mem F L p d n lam hn hLang true 0 c hc w,rfl⟩

local notation "act" => SourceLinearB00AlgebraicActionR8.action F L p d n lam hn hLang w c hc
local notation "inc" => SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang w c hc
local notation "C" => (StandardLinearRegularExtensionR8.scalars F n p).comap (B00).subtype
variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

include hKL in
theorem action_kernel (hn3 : 3≤n) : (act).ker=C := by
  ext x
  have hh := SetLike.ext_iff.mp (StandardKernelAlgebraicFaithfulnessR8.Linear.action_kernel F L n p hKL hn3) (inc x)
  exact hh

include hKL in
theorem scalar_normal (hn3 : 3≤n) : (C).Normal := by
  rw [←action_kernel F L p d n lam hn hLang w c hc hKL hn3]
  infer_instance

include hKL in
def quotientActionEquiv (hn3 : 3≤n) :
    letI := scalar_normal F L p d n lam hn hLang w c hc hKL hn3
    (B00 ⧸ C)≃*(act).range := by
  letI := scalar_normal F L p d n lam hn hLang w c hc hKL hn3
  exact (QuotientGroup.quotientMulEquivOfEq (action_kernel F L p d n lam hn hLang w c hc hKL hn3).symm).trans
    (QuotientGroup.quotientKerEquivRange act)

end Feit.SourceLinearB00KernelR8
