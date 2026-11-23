import Feit.SourceB00SchemeActionR8
import Feit.StandardKernelSchemeFaithfulnessR8

/-! The SAME source B00 has exactly the entire scalar subgroup as kernel
of its actual SL group-scheme action. The literal scalar quotient therefore
identifies with the image in scheme automorphisms. -/
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceB00SchemeKernelR8.Linear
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
local notation "act" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang w c hc
local notation "inc" => SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang w c hc
local notation "C" => (StandardLinearRegularExtensionR8.scalars F n p).comap (B00).subtype
variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

include hKL in
theorem action_kernel (hn3 : 3≤n) : (act).ker=C := by
  ext x
  exact SetLike.ext_iff.mp
    (StandardKernelSchemeFaithfulnessR8.Linear.action_kernel F L n p hKL hn3) (inc x)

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

end Feit.SourceB00SchemeKernelR8.Linear

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceB00SchemeKernelR8.Unitary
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

variable (hq : Nat.card F=p^f)

local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f w c hc
local notation "act" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f w c hc hq
local notation "inc" => SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f w c hc hq
local notation "C" => (StandardUnitaryRegularExtensionR8.scalars F K hquad n p).comap (B00).subtype
variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem action_kernel (hn3 : 3≤n) : (act).ker=C := by
  ext x
  exact SetLike.ext_iff.mp
    (StandardKernelSchemeFaithfulnessR8.Unitary.action_kernel F K L hquad n p f hq e hKL hn3) (inc x)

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

end Feit.SourceB00SchemeKernelR8.Unitary

