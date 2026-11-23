import Feit.SourceUnitaryB00AlgebraicActionR8
import Feit.StandardKernelAlgebraicFaithfulnessR8
import Feit.RegularWordReplacementR8

/-! The SAME source B00 is unchanged by the chosen special-left replacement.
Its literal algebraic matrix action has precisely the full scalar kernel,
so the actual quotient acts faithfully. No scheme action is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryB00KernelR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable [Algebra (ZMod p) K] (f : ℕ)
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e

open FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
variable (w : Index L (inverseFrobenius F L) d n lam→ℤ)
  (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "t" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f true 0 c hc
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p

local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f w c hc
local notation "oldT" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c hc hLang K hquad e f

theorem subgroup_eq_old : B00=(LL).map reg⊔Subgroup.zpowers oldT := by
  change (LL).map reg⊔Subgroup.zpowers t=_
  rw [SourceUnitarySpecialRegularWordR8.sourceWord_eq_regular]
  exact LeftCentralizerRationalizationR7.join_zpowers_left _ _ _ ⟨_,SourceUnitarySpecialRegularWordR8.correction_mem F L p d n lam hn hLang K hquad e true 0 c hc w,rfl⟩

variable (hq : Nat.card F=p^f)

local notation "act" => SourceUnitaryB00AlgebraicActionR8.action F L p d n lam hn hLang K hquad e f w c hc hq
local notation "inc" => SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq
local notation "C" => (StandardUnitaryRegularExtensionR8.scalars F K hquad n p).comap (B00).subtype
variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem action_kernel (hn3 : 3≤n) : (act).ker=C := by
  ext x
  have hh := SetLike.ext_iff.mp (StandardKernelAlgebraicFaithfulnessR8.Unitary.action_kernel F K L hquad n p f hq e hKL hn3) (inc x)
  exact hh

include hKL hq in
theorem scalar_normal (hn3 : 3≤n) : (C).Normal := by
  rw [←action_kernel F L p d n lam hn hLang K hquad e f w c hc hq hKL hn3]
  infer_instance

include hKL in
def quotientActionEquiv (hn3 : 3≤n) :
    letI := scalar_normal F L p d n lam hn hLang K hquad e f w c hc hq hKL hn3
    (B00 ⧸ C)≃*(act).range := by
  letI := scalar_normal F L p d n lam hn hLang K hquad e f w c hc hq hKL hn3
  exact (QuotientGroup.quotientMulEquivOfEq (action_kernel F L p d n lam hn hLang K hquad e f w c hc hq hKL hn3).symm).trans
    (QuotientGroup.quotientKerEquivRange act)

end Feit.SourceUnitaryB00KernelR8
