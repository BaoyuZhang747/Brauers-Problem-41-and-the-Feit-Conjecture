import Feit.SourceLinearSpecialRegularWordR8
import Feit.SourceLinearRegularCharacterCoverR8
import Feit.RegularWordReplacementR8

/-! The literal special-left source words generate the SAME regular and
character-stabilizer groups, with the entire scalar subgroup retained. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpecialRegularGroupsR8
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

variable (w : Index L (scalarFrobenius F L) d n lam→ℤ)
variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (scalarFrobenius F L) d n lam x)
  (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "a" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang b1 k1 c1 hc1
local notation "t" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang b2 k2 c2 hc2
local notation "oldA" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b1 k1 c1 hc1 hLang 
local notation "oldT" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b2 k2 c2 hc2 hLang 

theorem B0_eq : SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang w p a t=SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang w p oldA oldT := by
  change (LL).map reg⊔Subgroup.closure ({a,t}:Set _)=_
  rw [SourceLinearSpecialRegularWordR8.sourceWord_eq_regular,SourceLinearSpecialRegularWordR8.sourceWord_eq_regular]
  apply RegularWordReplacementR8.pair_left
  · exact ⟨_,SourceLinearSpecialRegularWordR8.correction_mem F L p d n lam hn hLang b1 k1 c1 hc1 w,rfl⟩
  · exact ⟨_,SourceLinearSpecialRegularWordR8.correction_mem F L p d n lam hn hLang b2 k2 c2 hc2 w,rfl⟩

theorem A0_eq : SourceLinearRegularWordCoverR8.A0 F n p a t=SourceLinearRegularWordCoverR8.A0 F n p oldA oldT := by
  change (reg).range⊔Subgroup.closure ({a,t}:Set _)=_
  rw [SourceLinearSpecialRegularWordR8.sourceWord_eq_regular,SourceLinearSpecialRegularWordR8.sourceWord_eq_regular]
  exact RegularWordReplacementR8.pair_left _ _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩

theorem B_eq (chi : Irr (SpecialLinearGroup (Fin n) F)) : SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang w p chi a t=SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang w p chi oldA oldT := by
  change _⊓SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang w p a t=_⊓SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang w p oldA oldT
  rw [B0_eq F L p d n lam hn hLang w b1 k1 c1 hc1 b2 k2 c2 hc2]

theorem A_eq (chi : Irr (SpecialLinearGroup (Fin n) F)) : SourceLinearRegularCharacterCoverR8.A F n p chi a t=SourceLinearRegularCharacterCoverR8.A F n p chi oldA oldT := by
  change _⊓SourceLinearRegularWordCoverR8.A0 F n p a t=_⊓SourceLinearRegularWordCoverR8.A0 F n p oldA oldT
  rw [A0_eq F L p d n lam hn hLang b1 k1 c1 hc1 b2 k2 c2 hc2]

end Feit.SourceLinearSpecialRegularGroupsR8
