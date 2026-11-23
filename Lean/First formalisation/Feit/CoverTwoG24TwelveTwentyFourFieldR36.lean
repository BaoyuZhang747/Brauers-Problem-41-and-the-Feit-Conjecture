import Feit.SmallUnitaryTwelfthFieldJoinR27

/-! The exact compositum in the outer24B branch of exc:cover-two-g24.
Only finite field arithmetic is derived here; the original character's
published value field and the chosen cover element remain separate inputs. -/
noncomputable section
namespace Feit.CoverTwoG24TwelveTwentyFourFieldR36

/-- Either square root of -6 gives the manuscript's exact compositum. -/
theorem twelve_sup_adjoin_of_sq_neg_six (a : ℂ) (ha : a ^ 2 = -6) :
    cyclotomicField 12 ⊔ IntermediateField.adjoin ℚ {a} = cyclotomicField 24 := by
  let b : ℂ := (Real.sqrt 3 : ℂ)
  have hb : b ^ 2 = 3 := by
    dsimp [b]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Complex.ofReal_ofNat]
  have hbne : b ≠ 0 := by
    intro h
    rw [h] at hb
    norm_num at hb
  have hb12 : b ∈ cyclotomicField 12 := by
    rw [← SmallUnitaryTwelfthFieldJoinR27.real_sqrt_three_join]
    exact (show IntermediateField.adjoin ℚ {b} ≤
      cyclotomicField 3 ⊔ IntermediateField.adjoin ℚ {b} from le_sup_right)
      (IntermediateField.subset_adjoin ℚ {b} (Set.mem_singleton b))
  let d : ℂ := a / b
  have hd : d ^ 2 = -2 := by
    dsimp [d]
    rw [div_pow, ha, hb]
    norm_num
  have h8 := SmallUnitaryEighthFieldJoinR27.four_sup_adjoin_of_sq_neg_two d hd
  have hd8 : d ∈ cyclotomicField 8 := by
    rw [← h8]
    exact (show IntermediateField.adjoin ℚ {d} ≤
      cyclotomicField 4 ⊔ IntermediateField.adjoin ℚ {d} from le_sup_right)
      (IntermediateField.subset_adjoin ℚ {d} (Set.mem_singleton d))
  have hjoin : cyclotomicField 12 ⊔ cyclotomicField 8 = cyclotomicField 24 := by
    simpa only [show Nat.lcm 12 8 = 24 from by decide] using
      (cyclotomicField_sup (by decide : 0 < 12) (by decide : 0 < 8))
  apply le_antisymm
  · refine sup_le (cyclotomicField_le_of_dvd (by decide : 12 ∣ 24)) ?_
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = a := Set.mem_singleton_iff.mp hx
    subst x
    have hd24 : d ∈ cyclotomicField 24 :=
      cyclotomicField_le_of_dvd (by decide : 8 ∣ 24) hd8
    have hb24 : b ∈ cyclotomicField 24 :=
      cyclotomicField_le_of_dvd (by decide : 12 ∣ 24) hb12
    have hrec : d * b = a := div_mul_cancel₀ a hbne
    rw [← hrec]
    exact (cyclotomicField 24).mul_mem hd24 hb24
  · let K : IntermediateField ℚ ℂ := cyclotomicField 12 ⊔ IntermediateField.adjoin ℚ {a}
    have haK : a ∈ K :=
      (show IntermediateField.adjoin ℚ {a} ≤ K from le_sup_right)
        (IntermediateField.subset_adjoin ℚ {a} (Set.mem_singleton a))
    have hbK : b ∈ K := (show cyclotomicField 12 ≤ K from le_sup_left) hb12
    have hdK : d ∈ K := K.div_mem haK hbK
    have h4K : cyclotomicField 4 ≤ K :=
      (cyclotomicField_le_of_dvd (by decide : 4 ∣ 12)).trans le_sup_left
    have h8K : cyclotomicField 8 ≤ K := by
      rw [← h8]
      refine sup_le h4K (IntermediateField.adjoin_le_iff.mpr ?_)
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hdK
    rw [← hjoin]
    exact sup_le (show cyclotomicField 12 ≤ K from le_sup_left) h8K

/-- Literal imaginary square-root convention for the degree3600 table row. -/
theorem imaginary_sqrt_six_join :
    cyclotomicField 12 ⊔ IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 6 : ℂ)} =
      cyclotomicField 24 := by
  apply twelve_sup_adjoin_of_sq_neg_six
  have hs : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Complex.ofReal_ofNat]
  rw [mul_pow, Complex.I_sq, hs]
  norm_num

end Feit.CoverTwoG24TwelveTwentyFourFieldR36
