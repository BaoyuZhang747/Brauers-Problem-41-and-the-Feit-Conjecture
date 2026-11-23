import Feit.SmallUnitaryTwelfthFieldJoinR27

/-! The literal twentieth-cyclotomic field join for the small-unitary row33
arithmetic clause. The original table and covering-group identifications are separate. -/

noncomputable section
namespace Feit.SmallUnitaryTwentiethFieldJoinR27

theorem five_sup_adjoin_of_sq_neg_five (a : ℂ) (ha : a ^ 2 = -5) :
    cyclotomicField 5 ⊔ IntermediateField.adjoin ℚ {a} = cyclotomicField 20 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  have hpoly : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hm : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      calc
        (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 5 - 1 := by ring
        _ = 0 := by rw [hζ.pow_eq_one]; ring
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  have hpow8 : ζ ^ 8 = ζ ^ 3 := by
    calc
      ζ ^ 8 = ζ ^ 5 * ζ ^ 3 := by ring
      _ = ζ ^ 3 := by rw [hζ.pow_eq_one, one_mul]
  let b : ℂ := 1 + 2 * (ζ + ζ ^ 4)
  have hb : b ^ 2 = 5 := by
    calc
      b ^ 2 = 1 + 4 * ζ + 4 * ζ ^ 2 + 4 * ζ ^ 4 + 8 * ζ ^ 5 + 4 * ζ ^ 8 := by
        dsimp [b]; ring
      _ = 5 + 4 * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by
        rw [hζ.pow_eq_one, hpow8]; ring
      _ = 5 := by rw [hpoly]; ring
  have hbne : b ≠ 0 := by
    intro h
    rw [h] at hb
    norm_num at hb
  let c : ℂ := Complex.I * b
  have hc : c ^ 2 = -5 := by
    dsimp [c]
    rw [mul_pow, Complex.I_sq, hb]
    norm_num
  have hac : a = c ∨ a = -c := sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hc.symm)
  have hζmem : ζ ∈ cyclotomicField 5 := mem_cyclotomicField_of_pow_eq_one hζ.pow_eq_one
  have hI4 : Complex.I ∈ cyclotomicField 4 :=
    mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
  apply le_antisymm
  · refine sup_le (cyclotomicField_le_of_dvd (by decide : 5 ∣ 20)) ?_
    have hζ20 : ζ ∈ cyclotomicField 20 :=
      cyclotomicField_le_of_dvd (by decide : 5 ∣ 20) hζmem
    have hI20 : Complex.I ∈ cyclotomicField 20 :=
      cyclotomicField_le_of_dvd (by decide : 4 ∣ 20) hI4
    have hb20 : b ∈ cyclotomicField 20 :=
      (cyclotomicField 20).add_mem (cyclotomicField 20).one_mem
        ((cyclotomicField 20).mul_mem ((cyclotomicField 20).natCast_mem 2)
          ((cyclotomicField 20).add_mem hζ20 (pow_mem hζ20 4)))
    have hc20 : c ∈ cyclotomicField 20 := (cyclotomicField 20).mul_mem hI20 hb20
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases hac with hac | hac
    · rw [hac]; exact hc20
    · rw [hac]; exact neg_mem hc20
  · let K : IntermediateField ℚ ℂ := cyclotomicField 5 ⊔ IntermediateField.adjoin ℚ {a}
    have hζK : ζ ∈ K := (show cyclotomicField 5 ≤ K from le_sup_left) hζmem
    have hbK : b ∈ K := K.add_mem K.one_mem
      (K.mul_mem (K.natCast_mem 2) (K.add_mem hζK (pow_mem hζK 4)))
    have haK : a ∈ K :=
      (show IntermediateField.adjoin ℚ {a} ≤ K from le_sup_right)
        (IntermediateField.subset_adjoin ℚ {a} (Set.mem_singleton a))
    have hcK : c ∈ K := by
      rcases hac with hac | hac
      · rw [hac] at haK; exact haK
      · have he : -a = c := by rw [hac]; simp only [neg_neg]
        rw [← he]; exact neg_mem haK
    have hrec : c / b = Complex.I := (div_eq_iff hbne).mpr rfl
    have hIK : Complex.I ∈ K := by rw [← hrec]; exact K.div_mem hcK hbK
    have h4K : cyclotomicField 4 ≤ K := by
      rw [cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 4)
        Complex.isPrimitiveRoot_I]
      exact IntermediateField.adjoin_le_iff.mpr (by
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact hIK)
    have hjoin : cyclotomicField 5 ⊔ cyclotomicField 4 = cyclotomicField 20 := by
      simpa only [show Nat.lcm 5 4 = 20 from by decide] using
        (cyclotomicField_sup (by decide : 0 < 5) (by decide : 0 < 4))
    rw [← hjoin]
    exact sup_le (show cyclotomicField 5 ≤ K from le_sup_left) h4K

theorem imaginary_sqrt_five_join :
    cyclotomicField 5 ⊔ IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 5 : ℂ)} =
      cyclotomicField 20 := by
  apply five_sup_adjoin_of_sq_neg_five
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Complex.ofReal_ofNat]
  rw [mul_pow, Complex.I_sq, hs]
  norm_num

end Feit.SmallUnitaryTwentiethFieldJoinR27
