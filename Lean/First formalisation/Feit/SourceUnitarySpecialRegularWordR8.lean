import Feit.SourceUnitaryFixedDiagonalAdjustmentR8
import Feit.SourceUnitaryRegularPointR8

/-! The literal preferred source word now has an actual special left factor.
Its diagonal compensation retains the SAME projective source point and lies
in every original rational weight subgroup. The preferred right coordinate
is unchanged; no relation between full corrected words is inferred here. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySpecialRegularWordR8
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

section Word
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "g" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e
local notation "old" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang K hquad e f

def diagonalCorrection : standardGU F K hquad n := SourceUnitaryFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang K hquad e g⁻¹

def sourceWord : StandardUnitaryRegularExtensionR8.Extension F K hquad n p :=
  StandardUnitaryRegularWordR8.word F K hquad n p
    (toGU F K hquad n (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g)) f (if b then 1 else 0) k

theorem sourceWord_left :
    (sourceWord F L p d n lam hn hLang K hquad e f b k c hc).left=
      toGU F K hquad n (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g) := rfl

theorem sourceWord_left_special :
    (sourceWord F L p d n lam hn hLang K hquad e f b k c hc).left∈(toGU F K hquad n).range :=
  ⟨SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g,rfl⟩

theorem sourceWord_right :
    (sourceWord F L p d n lam hn hLang K hquad e f b k c hc).right= (old).right := rfl

theorem sourceWord_eq_regular : sourceWord F L p d n lam hn hLang K hquad e f b k c hc=
    StandardUnitaryRegularExtensionR8.regular F K hquad n p
      (diagonalCorrection F L p d n lam hn hLang K hquad e b k c hc)*old := by
  apply SemidirectProduct.ext
  · change toGU F K hquad n (SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g)=
      diagonalCorrection F L p d n lam hn hLang K hquad e b k c hc*
        StandardUnitaryRegularActionR8.regularAction F K hquad n p 1 g
    rw [map_one]
    exact SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft_toGU F L d n lam hn hLang K hquad e g
  · change _=1*_
    exact (one_mul _).symm

theorem correction_mem (w : Index L (inverseFrobenius F L) d n lam→ℤ) :
    diagonalCorrection F L p d n lam hn hLang K hquad e b k c hc∈
      SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w :=
  SourceUnitaryFixedDiagonalAdjustmentR8.adjustment_mem F L d n lam hn hLang K hquad e g⁻¹ w

theorem correction_commute :
    Commute (diagonalCorrection F L p d n lam hn hLang K hquad e b k c hc) s :=
  SourceUnitaryFixedDiagonalAdjustmentR8.adjustment_commute F L d n lam hn hLang K hquad e g⁻¹

theorem sourceWord_projective (hq : Nat.card F=p^f) :
    StandardUnitaryRegularMatrixR8.projectiveAction F K hquad n p
      (sourceWord F L p d n lam hn hLang K hquad e f b k c hc) (ProjGenLinGroup.mk (s).val)=ProjGenLinGroup.mk (s).val := by
  rw [sourceWord_eq_regular,map_mul,MulAut.mul_apply,
    SourceUnitaryRegularPointR8.sourceWord_projective F L p d n lam hn hLang K hquad e f hq b k c hc,
    StandardUnitaryRegularMatrixR8.projective_mk,StandardUnitaryRegularMatrixR8.action_regular]
  have hh := (correction_commute F L p d n lam hn hLang K hquad e b k c hc).eq
  have hv : MulAut.conj (diagonalCorrection F L p d n lam hn hLang K hquad e b k c hc) s=s := by
    change _*s*_=_
    rw [hh,mul_inv_cancel_right]
  exact congrArg (fun x : standardGU F K hquad n=>ProjGenLinGroup.mk x.val) hv
end Word

variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (inverseFrobenius F L) d n lam x)
variable (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (inverseFrobenius F L) d n lam x)

theorem closure_pair_sourceWord (hq : Nat.card F=p^f) (x : StandardUnitaryRegularExtensionR8.Extension F K hquad n p)
    (hx : x∈Subgroup.closure ({sourceWord F L p d n lam hn hLang K hquad e f b1 k1 c1 hc1,
      sourceWord F L p d n lam hn hLang K hquad e f b2 k2 c2 hc2}:Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) :
    StandardUnitaryRegularMatrixR8.projectiveAction F K hquad n p x (ProjGenLinGroup.mk (s).val)=ProjGenLinGroup.mk (s).val :=
  RegularMatrixExtensionActionR8.closure_pair_fixed
    (StandardUnitaryRegularMatrixR8.projectiveAction F K hquad n p) (ProjGenLinGroup.mk (s).val) _ _
    (sourceWord_projective F L p d n lam hn hLang K hquad e f b1 k1 c1 hc1 hq)
    (sourceWord_projective F L p d n lam hn hLang K hquad e f b2 k2 c2 hc2 hq) x hx

end Feit.SourceUnitarySpecialRegularWordR8
