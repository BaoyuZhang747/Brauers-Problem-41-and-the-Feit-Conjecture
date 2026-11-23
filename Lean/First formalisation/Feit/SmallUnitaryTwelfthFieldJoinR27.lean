import Feit.SmallUnitaryEighthFieldJoinR27

/-! The literal twelfth-cyclotomic field join for the small-unitary row75
arithmetic clause. The original table and covering-group identifications are separate. -/

noncomputable section
namespace Feit.SmallUnitaryTwelfthFieldJoinR27

theorem three_sup_adjoin_of_sq_three (a : ℂ) (ha : a ^ 2 = 3) :
    cyclotomicField 3 ⊔ IntermediateField.adjoin ℚ {a} = cyclotomicField 12 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hpoly : ω ^ 2 + ω + 1 = 0 := by
    have hm : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc
        (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        _ = 0 := by rw [hω.pow_eq_one]; ring
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hω.ne_one (by decide)))
  let q : ℂ := 2 * ω + 1
  have hq : q ^ 2 = -3 := by
    calc
      q ^ 2 = 4 * (ω ^ 2 + ω + 1) - 3 := by dsimp [q]; ring
      _ = -3 := by rw [hpoly]; ring
  have hqne : q ≠ 0 := by
    intro h
    rw [h] at hq
    norm_num at hq
  let b : ℂ := Complex.I * q
  have hb : b ^ 2 = 3 := by
    dsimp [b]
    rw [mul_pow, Complex.I_sq, hq]
    norm_num
  have hab : a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hb.symm)
  have hωmem : ω ∈ cyclotomicField 3 := mem_cyclotomicField_of_pow_eq_one hω.pow_eq_one
  have hI4 : Complex.I ∈ cyclotomicField 4 :=
    mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
  apply le_antisymm
  · refine sup_le (cyclotomicField_le_of_dvd (by decide : 3 ∣ 12)) ?_
    have hω12 : ω ∈ cyclotomicField 12 :=
      cyclotomicField_le_of_dvd (by decide : 3 ∣ 12) hωmem
    have hI12 : Complex.I ∈ cyclotomicField 12 :=
      cyclotomicField_le_of_dvd (by decide : 4 ∣ 12) hI4
    have hq12 : q ∈ cyclotomicField 12 :=
      (cyclotomicField 12).add_mem
        ((cyclotomicField 12).mul_mem ((cyclotomicField 12).natCast_mem 2) hω12)
        (cyclotomicField 12).one_mem
    have hb12 : b ∈ cyclotomicField 12 := (cyclotomicField 12).mul_mem hI12 hq12
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases hab with hab | hab
    · rw [hab]; exact hb12
    · rw [hab]; exact neg_mem hb12
  · let K : IntermediateField ℚ ℂ := cyclotomicField 3 ⊔ IntermediateField.adjoin ℚ {a}
    have hωK : ω ∈ K := (show cyclotomicField 3 ≤ K from le_sup_left) hωmem
    have hqK : q ∈ K := K.add_mem (K.mul_mem (K.natCast_mem 2) hωK) K.one_mem
    have haK : a ∈ K :=
      (show IntermediateField.adjoin ℚ {a} ≤ K from le_sup_right)
        (IntermediateField.subset_adjoin ℚ {a} (Set.mem_singleton a))
    have hbK : b ∈ K := by
      rcases hab with hab | hab
      · rw [hab] at haK; exact haK
      · have he : -a = b := by rw [hab]; simp only [neg_neg]
        rw [← he]; exact neg_mem haK
    have hrec : b / q = Complex.I := (div_eq_iff hqne).mpr rfl
    have hIK : Complex.I ∈ K := by rw [← hrec]; exact K.div_mem hbK hqK
    have h4K : cyclotomicField 4 ≤ K := by
      rw [cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 4)
        Complex.isPrimitiveRoot_I]
      exact IntermediateField.adjoin_le_iff.mpr (by
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact hIK)
    have hjoin : cyclotomicField 3 ⊔ cyclotomicField 4 = cyclotomicField 12 := by
      simpa only [show Nat.lcm 3 4 = 12 from by decide] using
        (cyclotomicField_sup (by decide : 0 < 3) (by decide : 0 < 4))
    rw [← hjoin]
    exact sup_le (show cyclotomicField 3 ≤ K from le_sup_left) h4K

theorem real_sqrt_three_join :
    cyclotomicField 3 ⊔ IntermediateField.adjoin ℚ {(Real.sqrt 3 : ℂ)} =
      cyclotomicField 12 := by
  apply three_sup_adjoin_of_sq_three
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_ofNat]

end Feit.SmallUnitaryTwelfthFieldJoinR27
