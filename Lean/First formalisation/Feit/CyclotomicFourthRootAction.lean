import Feit.TwoPrimaryUnitSubgroups
import Feit.CyclotomicClosurePrimaryAction

/-! The actual two-primary coefficient action is cyclic when the coefficient
field contains a primitive fourth root. This proves the `i ∈ K` step in
`exc:local-global-extension`, without an assumed congruence condition. -/

noncomputable section
namespace Feit.CyclotomicPrimaryAction

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem neg_one_not_mem_action_range_of_fourth_root
    (K : IntermediateField F E) {m : ℕ} [NeZero m] (hfour : 4 ∣ m)
    {ζ η : E} (hζ : IsPrimitiveRoot ζ m) (hη : IsPrimitiveRoot η 4)
    (c : ℕ) (he : η = ζ ^ c) (hηK : η ∈ K) :
    (-1 : (ZMod m)ˣ) ∉ (action K hζ).range := by
  rintro ⟨σ, hσ⟩
  have hc := congrArg (fun f => f σ) (action_power_compatibility K hfour hζ hη c he)
  change ZMod.unitsMap hfour (action K hζ σ) = action K hη σ at hc
  have hneg : ZMod.unitsMap hfour (-1 : (ZMod m)ˣ) = -1 := by
    apply Units.ext
    change ZMod.cast (-1 : ZMod m) = (-1 : ZMod 4)
    rw [ZMod.cast_neg hfour, ZMod.cast_one hfour]
  rw [hσ, hneg] at hc
  have hfix := (IntermediateField.mem_fixingSubgroup_iff K σ.val).mp σ.property η hηK
  have hpow := action_spec K hη σ
  rw [← hc, show ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 by decide] at hpow
  have hpow' : η ^ 3 = η ^ 1 := by simpa only [pow_one] using hpow.symm.trans hfix
  have hf := hη.pow_inj (by decide : 3 < 4) (by decide : 1 < 4) hpow'
  omega

end Feit.CyclotomicPrimaryAction

namespace Feit.CyclotomicFourthRootAction

/-- A supplied primitive fourth root in K forces every fourth root into K. -/
theorem fourth_root_mem (K : IntermediateField ℚ ℂ) {η : ℂ}
    (hη : IsPrimitiveRoot η 4) (hηK : η ∈ K) {z : ℂ} (hz : z ^ 4 = 1) : z ∈ K := by
  obtain ⟨j, _, rfl⟩ := hη.eq_pow_of_pow_eq_one hz
  exact K.pow_mem hηK j

/-- The actual closure automorphisms fixing K have cyclic image on two-power
roots whenever K contains a primitive fourth root. No finite-dimensional
assumption is needed for this implication. -/
theorem action_range_isCyclic_of_primitive_fourth_root_mem
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    {η : ℂ} (hη : IsPrimitiveRoot η 4) (hηK : η ∈ K)
    (b : ℕ) {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (2 ^ b)) :
    IsCyclic (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ).range := by
  by_cases hb : b ≤ 2
  · let := (ZMod.isCyclic_units_two_pow_iff b).mpr hb
    infer_instance
  · have hfour : 4 ∣ 2 ^ b := by
      change 2 ^ 2 ∣ 2 ^ b
      exact pow_dvd_pow 2 (by omega)
    let z : cyclotomicClosure := ζ ^ (2 ^ b / 4)
    have hz : IsPrimitiveRoot z 4 :=
      CyclotomicPrimaryAction.primitive_divisor_power (pow_pos (by decide) b) hfour hζ
    have hzK : z ∈ IntermediateField.restrict hK := by
      apply (IntermediateField.mem_restrict hK z).mpr
      apply fourth_root_mem K hη hηK
      exact congrArg (fun x : cyclotomicClosure => (x : ℂ)) hz.pow_eq_one
    rcases TwoPrimaryUnitSubgroups.isCyclic_or_neg_one_mem b
      (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ).range with hc | hn
    · exact hc
    · exact (CyclotomicPrimaryAction.neg_one_not_mem_action_range_of_fourth_root
        (IntermediateField.restrict hK) hfour hζ hz (2 ^ b / 4) rfl hzK hn).elim

theorem action_range_isCyclic_of_I_mem
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    (b : ℕ) {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (2 ^ b)) :
    IsCyclic (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ).range :=
  action_range_isCyclic_of_primitive_fourth_root_mem K hK Complex.isPrimitiveRoot_I hI b hζ

end Feit.CyclotomicFourthRootAction
