import Feit.RootPositiveSpanSummandsR15

/-! Positivity determines the actual root-pairing base. The support is
recognized by positive-root indecomposability, without chamber or Weyl
transitivity as an input. -/
noncomputable section
namespace Feit.RootBasePositiveDeterminationR15
open RootPositiveSpanSummandsR15

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  (b c : P.Base)

theorem support_subset_of_isPos_iff (h : ∀ i, b.IsPos i ↔ c.IsPos i) :
    b.support ⊆ c.support := by
  intro a ha
  apply mem_support_of_indecomposable c a ((h a).mp (b.isPos_of_mem_support ha))
  intro i j hi hj he
  exact simple_indecomposable b a ha i j ((h i).mpr hi) ((h j).mpr hj) he

theorem support_eq_of_isPos_iff (h : ∀ i, b.IsPos i ↔ c.IsPos i) :
    b.support = c.support :=
  Finset.Subset.antisymm (support_subset_of_isPos_iff b c h)
    (support_subset_of_isPos_iff c b (fun i => (h i).symm))

theorem eq_of_support_eq (h : b.support = c.support) : b = c := by
  cases b
  cases c
  cases h
  rfl

theorem eq_of_isPos_iff (h : ∀ i, b.IsPos i ↔ c.IsPos i) : b = c :=
  eq_of_support_eq b c (support_eq_of_isPos_iff b c h)

end Feit.RootBasePositiveDeterminationR15
