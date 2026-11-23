import Feit.F4OriginalCoxeterUpperR30

/-! Lift the four literal nonreal table phases to the already chosen K12.
This supplies the unit argument of the original seven-row upper and matched
theorems; it introduces no new phase, character or coefficient-field input. -/
noncomputable section
namespace Feit.F4CoxeterLiteralPhasesR30
open F4OriginalCoxeterUpperR30 F4CoxeterCoefficientRowsR30 G2FixedSixCharacterR26

theorem exists_nonreal_unit (z : ℂ)
    (hz : z = Complex.I ∨ z = -Complex.I ∨ z = (zeta3 : ℂ) ∨
      z = (zeta3 : ℂ) ^ 2) :
    ∃ xi : (cyclotomicField 12)ˣ,
      (((xi : cyclotomicField 12) : ℂ) = z) ∧ NonrealPhase xi := by
  have hζ : (zeta3 : ℂ) ∈ cyclotomicField 12 :=
    (cyclotomicField_le_of_dvd (by decide : 3 ∣ 12))
      (mem_cyclotomicField_of_pow_eq_one zeta3_primitive.pow_eq_one)
  have hmem : z ∈ cyclotomicField 12 := by
    rcases hz with h | h | h | h
    · rw [h]
      exact twelfth_I_mem
    · rw [h]
      exact (cyclotomicField 12).neg_mem twelfth_I_mem
    · rw [h]
      exact hζ
    · rw [h]
      exact (cyclotomicField 12).pow_mem hζ 2
  have hne : z ≠ 0 := by
    rcases hz with h | h | h | h
    · rw [h]
      exact Complex.I_ne_zero
    · rw [h]
      exact neg_ne_zero.mpr Complex.I_ne_zero
    · rw [h]
      exact Units.ne_zero zeta3
    · rw [h]
      exact pow_ne_zero 2 (Units.ne_zero zeta3)
  let xi : (cyclotomicField 12)ˣ := Units.mk0 ⟨z, hmem⟩ (by
    intro h
    exact hne (congrArg Subtype.val h))
  exact ⟨xi, rfl, hz⟩

end Feit.F4CoxeterLiteralPhasesR30
