import Feit.SmallUnitaryEighthFieldJoinR27

/-! The three small quadratic containments used by the fixed characters
of the original 2.G2(4) cover. The character table is a separate input. -/
noncomputable section
namespace Feit.DoubleCoverSmallQuadraticFieldsR36

theorem adjoin_sq_neg_two_le_eight (a : ℂ) (ha : a ^ 2 = -2) :
    IntermediateField.adjoin ℚ {a} ≤ cyclotomicField 8 := by
  rw [← SmallUnitaryEighthFieldJoinR27.four_sup_adjoin_of_sq_neg_two a ha]
  exact le_sup_right

theorem adjoin_sq_two_le_eight (a : ℂ) (ha : a ^ 2 = 2) :
    IntermediateField.adjoin ℚ {a} ≤ cyclotomicField 8 := by
  have hb : (Complex.I * a) ^ 2 = -2 := by
    rw [mul_pow, Complex.I_sq, ha]
    norm_num
  have hb8 : Complex.I * a ∈ cyclotomicField 8 :=
    adjoin_sq_neg_two_le_eight _ hb
      (IntermediateField.subset_adjoin ℚ {Complex.I * a} (Set.mem_singleton _))
  have hI4 : Complex.I ∈ cyclotomicField 4 :=
    mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
  have hI8 : Complex.I ∈ cyclotomicField 8 :=
    cyclotomicField_le_of_dvd (by decide : 4 ∣ 8) hI4
  have hid : -(Complex.I * (Complex.I * a)) = a := by
    calc
      -(Complex.I * (Complex.I * a)) = -(Complex.I ^ 2 * a) := by ring
      _ = a := by rw [Complex.I_sq]; ring
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  change x ∈ cyclotomicField 8
  simpa only [hid] using
    (cyclotomicField 8).neg_mem ((cyclotomicField 8).mul_mem hI8 hb8)

theorem adjoin_sq_neg_three_le_three (a : ℂ) (ha : a ^ 2 = -3) :
    IntermediateField.adjoin ℚ {a} ≤ cyclotomicField 3 := by
  let omega : ℂ := (a - 1) / 2
  have homega : omega ^ 3 = 1 := by
    calc
      omega ^ 3 = 1 + ((a - 3) / 8) * (a ^ 2 + 3) := by dsimp [omega]; ring
      _ = 1 := by rw [ha]; ring
  have hmem : omega ∈ cyclotomicField 3 :=
    mem_cyclotomicField_of_pow_eq_one homega
  have hre : a = 2 * omega + 1 := by dsimp [omega]; ring
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  rw [hre]
  exact (cyclotomicField 3).add_mem
    ((cyclotomicField 3).mul_mem ((cyclotomicField 3).natCast_mem 2) hmem)
    (cyclotomicField 3).one_mem

end Feit.DoubleCoverSmallQuadraticFieldsR36
