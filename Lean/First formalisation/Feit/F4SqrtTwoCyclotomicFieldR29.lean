import Feit.SmallUnitaryEighthFieldJoinR27

/-! The real quadratic field in the F4 case lies in the same eighth
cyclotomic field already constructed for the small-unitary cases. -/
noncomputable section
namespace Feit.F4SqrtTwoCyclotomicFieldR29

theorem sqrt_two_mem : (Real.sqrt 2 : ℂ) ∈ cyclotomicField 8 := by
  have hleft : IntermediateField.adjoin ℚ {Complex.I} ≤ cyclotomicField 8 := by
    rw [← SmallUnitaryEighthFieldJoinR27.imaginary_sqrt_two_join]
    exact le_sup_left
  have hright : IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 2 : ℂ)} ≤
      cyclotomicField 8 := by
    rw [← SmallUnitaryEighthFieldJoinR27.imaginary_sqrt_two_join]
    exact le_sup_right
  have hi : Complex.I ∈ cyclotomicField 8 :=
    hleft (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hprod : Complex.I * (Real.sqrt 2 : ℂ) ∈ cyclotomicField 8 :=
    hright (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using
    (cyclotomicField 8).mul_mem ((cyclotomicField 8).neg_mem hi) hprod

theorem adjoin_sqrt_two_le :
    IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)} ≤ cyclotomicField 8 := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  rcases Set.mem_singleton_iff.mp hz with rfl
  exact sqrt_two_mem

end Feit.F4SqrtTwoCyclotomicFieldR29
