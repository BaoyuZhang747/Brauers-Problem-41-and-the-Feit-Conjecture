import Feit.CoverTwoG24SeventhFieldR36

/-! The single seventh/twenty-eighth field join used for the original
index-two character of 2.2E6(2). The table and group inputs are separate. -/
noncomputable section
namespace Feit.E6TwoSeventhFieldJoinR42

/-- The same square root of seven adjoins exactly the missing fourth roots. -/
theorem seven_sup_adjoin_of_sq_seven (a : ℂ) (ha : a ^ 2 = 7) :
    cyclotomicField 7 ⊔ IntermediateField.adjoin ℚ {a} = cyclotomicField 28 := by
  have hane : a ≠ 0 := by
    intro h
    norm_num [h] at ha
  have hIa : (Complex.I * a) ^ 2 = -7 := by
    rw [mul_pow, Complex.I_sq, ha]
    norm_num
  have hIa7 : Complex.I * a ∈ cyclotomicField 7 :=
    CoverTwoG24SeventhFieldR36.mem_of_sq_neg_seven _ hIa
  have hI4 : Complex.I ∈ cyclotomicField 4 :=
    mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
  have hI28 : Complex.I ∈ cyclotomicField 28 :=
    cyclotomicField_le_of_dvd (by decide : 4 ∣ 28) hI4
  have hIa28 : Complex.I * a ∈ cyclotomicField 28 :=
    cyclotomicField_le_of_dvd (by decide : 7 ∣ 28) hIa7
  have hid : -(Complex.I * (Complex.I * a)) = a := by
    calc
      -(Complex.I * (Complex.I * a)) = -(Complex.I ^ 2 * a) := by ring
      _ = a := by rw [Complex.I_sq]; ring
  have ha28 : a ∈ cyclotomicField 28 := by
    rw [← hid]
    exact (cyclotomicField 28).neg_mem ((cyclotomicField 28).mul_mem hI28 hIa28)
  apply le_antisymm
  · refine sup_le (cyclotomicField_le_of_dvd (by decide : 7 ∣ 28)) ?_
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ha28
  · let K : IntermediateField ℚ ℂ := cyclotomicField 7 ⊔ IntermediateField.adjoin ℚ {a}
    have haK : a ∈ K :=
      (show IntermediateField.adjoin ℚ {a} ≤ K from le_sup_right)
        (IntermediateField.subset_adjoin ℚ {a} (Set.mem_singleton a))
    have hIaK : Complex.I * a ∈ K :=
      (show cyclotomicField 7 ≤ K from le_sup_left) hIa7
    have hrec : (Complex.I * a) / a = Complex.I := (div_eq_iff hane).mpr rfl
    have hIK : Complex.I ∈ K := by
      rw [← hrec]
      exact K.div_mem hIaK haK
    have h4K : cyclotomicField 4 ≤ K := by
      rw [cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 4)
        Complex.isPrimitiveRoot_I]
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hIK
    have hjoin : cyclotomicField 7 ⊔ cyclotomicField 4 = cyclotomicField 28 := by
      simpa only [show Nat.lcm 7 4 = 28 from by decide] using
        (cyclotomicField_sup (by decide : 0 < 7) (by decide : 0 < 4))
    rw [← hjoin]
    exact sup_le (show cyclotomicField 7 ≤ K from le_sup_left) h4K

end Feit.E6TwoSeventhFieldJoinR42
