import Feit.B3LinearOriginalSixUppersR48

/-! The field-case split needed to use the original six upper extensions:
square q makes all three prescribed fields rational. This consumes only
real-square-root and intermediate-field APIs; no new field theory is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixFieldCasesR48
open B3LinearOriginalSixUppersR48

theorem nonhook_field (q : ℕ) (k : Fin 3) (hk : k≠1) : coefficientField q k=⊥ := by
  simp only [coefficientField,if_neg hk]

theorem square_root_field (a : ℕ) :
    IntermediateField.adjoin ℚ {((Real.sqrt ((a^2 : ℕ) : ℝ) : ℝ) : ℂ)}=⊥ := by
  apply le_antisymm ?_ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  have hx' : x=((Real.sqrt ((a^2 : ℕ) : ℝ) : ℝ) : ℂ) := Set.mem_singleton_iff.mp hx
  rw [hx']
  have hsqrt : Real.sqrt ((a^2 : ℕ) : ℝ)=(a : ℝ) := by
    rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg a)]
  rw [hsqrt]
  apply IntermediateField.mem_bot.mpr
  refine ⟨(a : ℚ),?_⟩
  norm_cast

theorem even_power_fields (p f : ℕ) (hf : Even f) (k : Fin 3) :
    coefficientField (p^f) k=⊥ := by
  obtain ⟨m,rfl⟩ := hf
  by_cases hk : k=1
  · simp only [coefficientField,if_pos hk]
    rw [show p^(m+m)=(p^m)^2 by rw [pow_add,pow_two]]
    exact square_root_field (p^m)
  · exact nonhook_field (p^(m+m)) k hk

theorem nonrational_requires_odd_hook (p f : ℕ) (k : Fin 3)
    (h : coefficientField (p^f) k≠⊥) : k=1 ∧ Odd f := by
  constructor
  · by_contra hk
    exact h (nonhook_field (p^f) k hk)
  · rcases Nat.even_or_odd f with hf | hf
    · exact False.elim (h (even_power_fields p f hf k))
    · exact hf

end Feit.B3LinearOriginalSixFieldCasesR48
