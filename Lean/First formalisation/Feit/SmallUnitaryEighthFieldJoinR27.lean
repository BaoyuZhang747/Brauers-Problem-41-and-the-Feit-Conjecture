import Feit.FaithfulCyclicCharacterExtensionR12
import Mathlib.Analysis.Real.Sqrt

/-! The literal eighth-cyclotomic field join used in the small-unitary
index-two cases. The table fields and original covering groups are separate. -/

noncomputable section
namespace Feit.SmallUnitaryEighthFieldJoinR27

theorem four_sup_adjoin_of_sq_neg_two (a : ℂ) (ha : a ^ 2 = -2) :
    cyclotomicField 4 ⊔ IntermediateField.adjoin ℚ {a} = cyclotomicField 8 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)
  have hζ : IsPrimitiveRoot ζ 8 := Complex.isPrimitiveRoot_exp 8 (by decide)
  have hζ4 : ζ ^ 4 = -1 :=
    (IsPrimitiveRoot.pow (n := 8) (a := 4) (b := 2) (by decide) hζ
      (by decide)).eq_neg_one_of_two_right
  have hζ5 : ζ ^ 5 = -ζ := by
    calc
      ζ ^ 5 = ζ ^ 4 * ζ := by ring
      _ = -ζ := by rw [hζ4]; ring
  have hζ6 : ζ ^ 6 = -(ζ ^ 2) := by
    calc
      ζ ^ 6 = ζ ^ 4 * ζ ^ 2 := by ring
      _ = -(ζ ^ 2) := by rw [hζ4]; ring
  let b : ℂ := ζ + ζ ^ 3
  have hb : b ^ 2 = -2 := by
    calc
      b ^ 2 = ζ ^ 2 + 2 * ζ ^ 4 + ζ ^ 6 := by dsimp [b]; ring
      _ = -2 := by rw [hζ4, hζ6]; ring
  have hab : a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hb.symm)
  have hrec : b * (1 - ζ ^ 2) / 2 = ζ := by
    apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    calc
      b * (1 - ζ ^ 2) = ζ - ζ ^ 5 := by dsimp [b]; ring
      _ = ζ * 2 := by rw [hζ5]; ring
  have hζmem : ζ ∈ cyclotomicField 8 := mem_cyclotomicField_of_pow_eq_one hζ.pow_eq_one
  have hbmem : b ∈ cyclotomicField 8 :=
    (cyclotomicField 8).add_mem hζmem (pow_mem hζmem 3)
  apply le_antisymm
  · refine sup_le (cyclotomicField_le_of_dvd (by decide : 4 ∣ 8)) ?_
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases hab with hab | hab
    · rw [hab]; exact hbmem
    · rw [hab]; exact neg_mem hbmem
  · let K : IntermediateField ℚ ℂ := cyclotomicField 4 ⊔ IntermediateField.adjoin ℚ {a}
    have haK : a ∈ K :=
      (show IntermediateField.adjoin ℚ {a} ≤ K from le_sup_right)
        (IntermediateField.subset_adjoin ℚ {a} (Set.mem_singleton a))
    have hbK : b ∈ K := by
      rcases hab with hab | hab
      · rw [hab] at haK; exact haK
      · have he : -a = b := by rw [hab]; simp only [neg_neg]
        rw [← he]; exact neg_mem haK
    have hζ2 : ζ ^ 2 ∈ cyclotomicField 4 :=
      mem_cyclotomicField_of_pow_eq_one
        (IsPrimitiveRoot.pow (n := 8) (a := 2) (b := 4) (by decide) hζ
          (by decide)).pow_eq_one
    have hζ2K : ζ ^ 2 ∈ K :=
      (show cyclotomicField 4 ≤ K from le_sup_left) hζ2
    rw [cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 8) hζ]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change ζ ∈ K
    rw [← hrec]
    exact K.div_mem (K.mul_mem hbK (K.sub_mem K.one_mem hζ2K)) (K.natCast_mem 2)

theorem imaginary_sqrt_two_join :
    IntermediateField.adjoin ℚ {Complex.I} ⊔
        IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 2 : ℂ)} =
      cyclotomicField 8 := by
  rw [← cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 4)
    Complex.isPrimitiveRoot_I]
  apply four_sup_adjoin_of_sq_neg_two
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
  rw [mul_pow, Complex.I_sq, hs]
  norm_num

end Feit.SmallUnitaryEighthFieldJoinR27
