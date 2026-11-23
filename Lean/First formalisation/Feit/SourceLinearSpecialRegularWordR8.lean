import Feit.SourceLinearFixedDiagonalAdjustmentR8
import Feit.SourceLinearRegularPointR8

/-! The literal preferred source word now has an actual special left factor.
Its diagonal compensation retains the SAME projective source point and lies
in every original rational weight subgroup. The preferred right coordinate
is unchanged; no relation between full corrected words is inferred here. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpecialRegularWordR8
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

section Word
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "g" => SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang
local notation "old" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang

def diagonalCorrection : GeneralLinearGroup (Fin n) F := SourceLinearFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang g⁻¹

def sourceWord : StandardLinearRegularExtensionR8.Extension F n p :=
  StandardLinearRegularWordR8.word F n p
    (SpecialLinearGroup.toGL (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g)) (if b then 1 else 0) k

theorem sourceWord_left :
    (sourceWord F L p d n lam hn hLang b k c hc).left=
      SpecialLinearGroup.toGL (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g) := rfl

theorem sourceWord_left_special :
    (sourceWord F L p d n lam hn hLang b k c hc).left∈(SpecialLinearGroup.toGL).range :=
  ⟨SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g,rfl⟩

theorem sourceWord_right :
    (sourceWord F L p d n lam hn hLang b k c hc).right= (old).right := rfl

theorem sourceWord_eq_regular : sourceWord F L p d n lam hn hLang b k c hc=
    StandardLinearRegularExtensionR8.regular F n p
      (diagonalCorrection F L p d n lam hn hLang b k c hc)*old := by
  apply SemidirectProduct.ext
  · change SpecialLinearGroup.toGL (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g)=
      diagonalCorrection F L p d n lam hn hLang b k c hc*
        StandardLinearRegularActionR8.productAction F (Fin n) p 1 g
    rw [map_one]
    exact SourceLinearFixedDiagonalAdjustmentR8.specialLeft_toGL F L d n lam hn hLang g
  · change _=1*_
    exact (one_mul _).symm

theorem correction_mem (w : Index L (scalarFrobenius F L) d n lam→ℤ) :
    diagonalCorrection F L p d n lam hn hLang b k c hc∈
      SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w :=
  SourceLinearFixedDiagonalAdjustmentR8.adjustment_mem F L d n lam hn hLang g⁻¹ w

theorem correction_commute :
    Commute (diagonalCorrection F L p d n lam hn hLang b k c hc) s :=
  SourceLinearFixedDiagonalAdjustmentR8.adjustment_commute F L d n lam hn hLang g⁻¹

theorem sourceWord_projective :
    StandardLinearRegularMatrixR8.projectiveAction F n p
      (sourceWord F L p d n lam hn hLang b k c hc) (ProjGenLinGroup.mk s)=ProjGenLinGroup.mk s := by
  rw [sourceWord_eq_regular,map_mul,MulAut.mul_apply,
    SourceLinearRegularPointR8.sourceWord_projective F L p d n lam hn hLang b k c hc,
    StandardLinearRegularMatrixR8.projective_mk,StandardLinearRegularMatrixR8.action_regular]
  have hh := (correction_commute F L p d n lam hn hLang b k c hc).eq
  have hv : MulAut.conj (diagonalCorrection F L p d n lam hn hLang b k c hc) s=s := by
    change _*s*_=_
    rw [hh,mul_inv_cancel_right]
  exact congrArg (fun x : GeneralLinearGroup (Fin n) F=>ProjGenLinGroup.mk x) hv
end Word

variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (scalarFrobenius F L) d n lam x)
variable (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (scalarFrobenius F L) d n lam x)

theorem closure_pair_sourceWord (x : StandardLinearRegularExtensionR8.Extension F n p)
    (hx : x∈Subgroup.closure ({sourceWord F L p d n lam hn hLang b1 k1 c1 hc1,
      sourceWord F L p d n lam hn hLang b2 k2 c2 hc2}:Set (StandardLinearRegularExtensionR8.Extension F n p))) :
    StandardLinearRegularMatrixR8.projectiveAction F n p x (ProjGenLinGroup.mk s)=ProjGenLinGroup.mk s :=
  RegularMatrixExtensionActionR8.closure_pair_fixed
    (StandardLinearRegularMatrixR8.projectiveAction F n p) (ProjGenLinGroup.mk s) _ _
    (sourceWord_projective F L p d n lam hn hLang b1 k1 c1 hc1)
    (sourceWord_projective F L p d n lam hn hLang b2 k2 c2 hc2) x hx

end Feit.SourceLinearSpecialRegularWordR8
