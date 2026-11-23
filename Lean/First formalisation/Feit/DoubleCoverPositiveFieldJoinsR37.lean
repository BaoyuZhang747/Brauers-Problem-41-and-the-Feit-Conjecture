import Feit.CoverTwoG24TwelveTwentyFourFieldR36
import Feit.SmallUnitaryTwentiethFieldJoinR27

/-! The positive quadratic joins and real-sixteenth containment required by
the original 2.F4(2) table. No character-table fact is assumed here. -/
noncomputable section
namespace Feit.DoubleCoverPositiveFieldJoinsR37

theorem twelve_sup_adjoin_of_sq_six (a : ℂ) (ha : a ^ 2 = 6) :
    cyclotomicField 12 ⊔ IntermediateField.adjoin ℚ {a} = cyclotomicField 24 := by
  have hIa : (Complex.I * a) ^ 2 = -6 := by
    rw [mul_pow, Complex.I_sq, ha]
    norm_num
  have hj := CoverTwoG24TwelveTwentyFourFieldR36.twelve_sup_adjoin_of_sq_neg_six
    (Complex.I * a) hIa
  have hI4 : Complex.I ∈ cyclotomicField 4 :=
    mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
  have hI12 : Complex.I ∈ cyclotomicField 12 :=
    cyclotomicField_le_of_dvd (by decide : 4 ∣ 12) hI4
  have hrec : -(Complex.I * (Complex.I * a)) = a := by
    calc
      _ = -(Complex.I ^ 2 * a) := by ring
      _ = a := by rw [Complex.I_sq]; ring
  apply le_antisymm
  · apply sup_le (cyclotomicField_le_of_dvd (by decide : 12 ∣ 24))
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = a := Set.mem_singleton_iff.mp hx
    subst x
    change a ∈ cyclotomicField 24
    have hIa24 : Complex.I * a ∈ cyclotomicField 24 := by
      rw [← hj]
      exact (show IntermediateField.adjoin ℚ {Complex.I * a} ≤
        cyclotomicField 12 ⊔ IntermediateField.adjoin ℚ {Complex.I * a} from le_sup_right)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    have hI24 := cyclotomicField_le_of_dvd (by decide : 12 ∣ 24) hI12
    simpa only [hrec] using (cyclotomicField 24).neg_mem
      ((cyclotomicField 24).mul_mem hI24 hIa24)
  · let K : IntermediateField ℚ ℂ := cyclotomicField 12 ⊔ IntermediateField.adjoin ℚ {a}
    have haK : a ∈ K := (show IntermediateField.adjoin ℚ {a} ≤ K from le_sup_right)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    have hIK : Complex.I ∈ K := (show cyclotomicField 12 ≤ K from le_sup_left) hI12
    rw [← hj]
    refine sup_le (show cyclotomicField 12 ≤ K from le_sup_left)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact K.mul_mem hIK haK

theorem twenty_sup_adjoin_of_sq_ten (a : ℂ) (ha : a ^ 2 = 10) :
    cyclotomicField 20 ⊔ IntermediateField.adjoin ℚ {a} = cyclotomicField 40 := by
  let b : ℂ := (Real.sqrt 5 : ℂ)
  have hb : b ^ 2 = 5 := by
    dsimp [b]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Complex.ofReal_ofNat]
  have hbne : b ≠ 0 := by
    intro h
    rw [h] at hb
    norm_num at hb
  have hI4 : Complex.I ∈ cyclotomicField 4 :=
    mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
  have hI20 : Complex.I ∈ cyclotomicField 20 :=
    cyclotomicField_le_of_dvd (by decide : 4 ∣ 20) hI4
  have hIb20 : Complex.I * b ∈ cyclotomicField 20 := by
    rw [← SmallUnitaryTwentiethFieldJoinR27.imaginary_sqrt_five_join]
    exact (show IntermediateField.adjoin ℚ {Complex.I * b} ≤
      cyclotomicField 5 ⊔ IntermediateField.adjoin ℚ {Complex.I * b} from le_sup_right)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hib : -(Complex.I * (Complex.I * b)) = b := by
    calc
      _ = -(Complex.I ^ 2 * b) := by ring
      _ = b := by rw [Complex.I_sq]; ring
  have hb20 : b ∈ cyclotomicField 20 := by
    simpa only [hib] using (cyclotomicField 20).neg_mem
      ((cyclotomicField 20).mul_mem hI20 hIb20)
  let d : ℂ := Complex.I * a / b
  have hd : d ^ 2 = -2 := by
    dsimp [d]
    rw [div_pow, mul_pow, Complex.I_sq, ha, hb]
    norm_num
  have h8 := SmallUnitaryEighthFieldJoinR27.four_sup_adjoin_of_sq_neg_two d hd
  have hd8 : d ∈ cyclotomicField 8 := by
    rw [← h8]
    exact (show IntermediateField.adjoin ℚ {d} ≤
      cyclotomicField 4 ⊔ IntermediateField.adjoin ℚ {d} from le_sup_right)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hdb : d * b = Complex.I * a := div_mul_cancel₀ _ hbne
  have hrec : -(Complex.I * d) * b = a := by
    calc
      _ = -(Complex.I * (d * b)) := by ring
      _ = -(Complex.I ^ 2 * a) := by rw [hdb]; ring
      _ = a := by rw [Complex.I_sq]; ring
  have hjoin : cyclotomicField 20 ⊔ cyclotomicField 8 = cyclotomicField 40 := by
    simpa only [show Nat.lcm 20 8 = 40 from by decide] using
      (cyclotomicField_sup (by decide : 0 < 20) (by decide : 0 < 8))
  apply le_antisymm
  · refine sup_le (cyclotomicField_le_of_dvd (by decide : 20 ∣ 40)) ?_
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    have hd40 := cyclotomicField_le_of_dvd (by decide : 8 ∣ 40) hd8
    have hb40 := cyclotomicField_le_of_dvd (by decide : 20 ∣ 40) hb20
    have hI40 := cyclotomicField_le_of_dvd (by decide : 20 ∣ 40) hI20
    rw [← hrec]
    exact (cyclotomicField 40).mul_mem
      ((cyclotomicField 40).neg_mem ((cyclotomicField 40).mul_mem hI40 hd40)) hb40
  · let K : IntermediateField ℚ ℂ := cyclotomicField 20 ⊔ IntermediateField.adjoin ℚ {a}
    have haK : a ∈ K := (show IntermediateField.adjoin ℚ {a} ≤ K from le_sup_right)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    have hbK : b ∈ K := (show cyclotomicField 20 ≤ K from le_sup_left) hb20
    have hIK : Complex.I ∈ K := (show cyclotomicField 20 ≤ K from le_sup_left) hI20
    have hdK : d ∈ K := K.div_mem (K.mul_mem hIK haK) hbK
    have h4K : cyclotomicField 4 ≤ K :=
      (cyclotomicField_le_of_dvd (by decide : 4 ∣ 20)).trans le_sup_left
    have h8K : cyclotomicField 8 ≤ K := by
      rw [← h8]
      refine sup_le h4K (IntermediateField.adjoin_le_iff.mpr ?_)
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hdK
    rw [← hjoin]
    exact sup_le (show cyclotomicField 20 ≤ K from le_sup_left) h8K

theorem real_sixteenth_adjoin_le (z : ℂ) (hz : z ^ 16 = 1) :
    IntermediateField.adjoin ℚ {z + z⁻¹} ≤ cyclotomicField 16 := by
  have hm : z ∈ cyclotomicField 16 := mem_cyclotomicField_of_pow_eq_one hz
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact (cyclotomicField 16).add_mem hm ((cyclotomicField 16).inv_mem hm)

end Feit.DoubleCoverPositiveFieldJoinsR37
