import Feit.SmallUnitaryTwelfthFieldJoinR27

/-! The degree4096 character's quadratic field lies in the seventh
cyclotomic field. This is the explicit finite period calculation used in
exc:cover-two-g24; the original ATLAS character field remains a separate input. -/
noncomputable section
namespace Feit.CoverTwoG24SeventhFieldR36

/-- Either square root of -7 is in the actual complex seventh cyclotomic field. -/
theorem mem_of_sq_neg_seven (a : ℂ) (ha : a ^ 2 = -7) : a ∈ cyclotomicField 7 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have hsum : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hm : (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      calc
        (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 7 - 1 := by ring
        _ = 0 := by rw [hζ.pow_eq_one]; ring
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  let b : ℂ := 1 + 2 * (ζ + ζ ^ 2 + ζ ^ 4)
  have hb : b ^ 2 = -7 := by
    calc
      b ^ 2 = 8 * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) +
          4 * ζ * (ζ ^ 7 - 1) - 7 := by dsimp [b]; ring
      _ = -7 := by rw [hsum, hζ.pow_eq_one]; ring
  have hζmem : ζ ∈ cyclotomicField 7 := mem_cyclotomicField_of_pow_eq_one hζ.pow_eq_one
  have hbmem : b ∈ cyclotomicField 7 :=
    (cyclotomicField 7).add_mem (cyclotomicField 7).one_mem
      ((cyclotomicField 7).mul_mem ((cyclotomicField 7).natCast_mem 2)
        ((cyclotomicField 7).add_mem
          ((cyclotomicField 7).add_mem hζmem ((cyclotomicField 7).pow_mem hζmem 2))
          ((cyclotomicField 7).pow_mem hζmem 4)))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hb.symm) with h | h
  · rw [h]; exact hbmem
  · rw [h]; exact (cyclotomicField 7).neg_mem hbmem

/-- Literal imaginary square-root field for the same table row. -/
theorem adjoin_imaginary_sqrt_seven_le :
    IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 7 : ℂ)} ≤ cyclotomicField 7 := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  apply mem_of_sq_neg_seven
  have hs : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
      Complex.ofReal_ofNat]
  rw [mul_pow, Complex.I_sq, hs]
  norm_num

end Feit.CoverTwoG24SeventhFieldR36
