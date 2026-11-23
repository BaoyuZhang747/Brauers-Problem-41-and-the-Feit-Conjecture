import Feit.SourceUnitarySpecialRegularWordR8
import Feit.SourceUnitaryRegularCharacterCoverR8
import Feit.RegularWordReplacementR8

/-! The literal special-left source words generate the SAME regular and
character-stabilizer groups, with the entire scalar subgroup retained. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySpecialRegularGroupsR8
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

variable (w : Index L (inverseFrobenius F L) d n lam→ℤ)
variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (inverseFrobenius F L) d n lam x)
  (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "a" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f b1 k1 c1 hc1
local notation "t" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f b2 k2 c2 hc2
local notation "oldA" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b1 k1 c1 hc1 hLang K hquad e f
local notation "oldT" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b2 k2 c2 hc2 hLang K hquad e f

theorem B0_eq : SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e w p a t=SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e w p oldA oldT := by
  change (LL).map reg⊔Subgroup.closure ({a,t}:Set _)=_
  rw [SourceUnitarySpecialRegularWordR8.sourceWord_eq_regular,SourceUnitarySpecialRegularWordR8.sourceWord_eq_regular]
  apply RegularWordReplacementR8.pair_left
  · exact ⟨_,SourceUnitarySpecialRegularWordR8.correction_mem F L p d n lam hn hLang K hquad e b1 k1 c1 hc1 w,rfl⟩
  · exact ⟨_,SourceUnitarySpecialRegularWordR8.correction_mem F L p d n lam hn hLang K hquad e b2 k2 c2 hc2 w,rfl⟩

theorem A0_eq : SourceUnitaryRegularWordCoverR8.A0 F K hquad n p a t=SourceUnitaryRegularWordCoverR8.A0 F K hquad n p oldA oldT := by
  change (reg).range⊔Subgroup.closure ({a,t}:Set _)=_
  rw [SourceUnitarySpecialRegularWordR8.sourceWord_eq_regular,SourceUnitarySpecialRegularWordR8.sourceWord_eq_regular]
  exact RegularWordReplacementR8.pair_left _ _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩

theorem B_eq (chi : Irr (standardSU F K hquad n)) : SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e w p chi a t=SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e w p chi oldA oldT := by
  change _⊓SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e w p a t=_⊓SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e w p oldA oldT
  rw [B0_eq F L p d n lam hn hLang K hquad e f w b1 k1 c1 hc1 b2 k2 c2 hc2]

theorem A_eq (chi : Irr (standardSU F K hquad n)) : SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t=SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi oldA oldT := by
  change _⊓SourceUnitaryRegularWordCoverR8.A0 F K hquad n p a t=_⊓SourceUnitaryRegularWordCoverR8.A0 F K hquad n p oldA oldT
  rw [A0_eq F L p d n lam hn hLang K hquad e f b1 k1 c1 hc1 b2 k2 c2 hc2]

end Feit.SourceUnitarySpecialRegularGroupsR8
