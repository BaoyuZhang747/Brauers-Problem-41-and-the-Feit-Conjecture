import Feit.AbelianTwoExtensionConductor

/-! The actual degree and conductor passage of
`cla:quadratic-extension-field`. The prescribed normal character may have
a quadratic, rather than rational, value field. Relative degree is derived
from the actual extension orbit and transferred through the field tower. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticBaseExtensionConductor
open NumberField
open scoped IsMulCommutative

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    [IsMulCommutative (A ⧸ N)] (θ : Irr N) (X : CharacterExtensions N θ)

theorem absolute_degree_dvd (hquadratic : Module.finrank ℚ θ.field ≤ 2)
    (hA : BrauerRealisationInput A) (hQ : IsPGroup 2 (A ⧸ N)) :
    Module.finrank ℚ X.val.field ∣ 2 * Nat.card (A ⧸ N) := by
  have hK : HasCyclotomicConductor θ.field := by
    rw [← θ.realization_field]
    exact θ.realization.hasCyclotomicConductor
  obtain ⟨n, hn, hKn⟩ := hK
  letI : NeZero n := ⟨hn.ne'⟩
  letI : FiniteDimensional ℚ θ.field := RelativePrimarySeparation.finite_of_le hKn
  have hpos : 0 < Module.finrank ℚ θ.field := Module.finrank_pos
  have hk : Module.finrank ℚ θ.field ∣ 2 := by
    have hh : Module.finrank ℚ θ.field = 1 ∨ Module.finrank ℚ θ.field = 2 := by omega
    rcases hh with hh | hh <;> simp [hh]
  have hle := CharacterExtensions.field_le N θ X
  have hd := AbelianTwoExtensionDegree.relative_degree_dvd N θ X θ.field
    (hKn.trans (cyclotomicField_le_closure hn)) le_rfl hA hQ
  rw [sup_eq_right.mpr hle] at hd
  rw [← IntermediateField.finrank_bot_mul_relfinrank hle]
  exact Nat.mul_dvd_mul hk hd

/-- Same prescribed X, with the literal source modulus 8*|A/N|*r.
The detector's unramifiedness is the only ramification premise. -/
theorem field_and_conductor (hquadratic : Module.finrank ℚ θ.field ≤ 2)
    (hA : BrauerRealisationInput A) (hQ : IsPGroup 2 (A ⧸ N))
    {r : ℕ} (hr : 0 < r)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1) :
    X.val.field ≤ cyclotomicField (8 * Nat.card (A ⧸ N) * r) ∧
      X.val.conductor ∣ 8 * Nat.card (A ⧸ N) * r := by
  have hC : HasCyclotomicConductor X.val.field := by
    rw [← X.val.realization_field]
    exact X.val.realization.hasCyclotomicConductor
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQ
  have hd : Module.finrank ℚ X.val.field ∣ 2 ^ (a + 1) := by
    simpa only [ha, pow_succ'] using absolute_degree_dvd N θ X hquadratic hA hQ
  have hidx : 4 * 2 ^ (a + 1) * r = 8 * Nat.card (A ⧸ N) * r := by
    rw [ha, pow_succ]
    ring
  rw [← hidx]
  exact ⟨AbelianTwoConductorBound.field_le X.val.field hC hr hd he,
    AbelianTwoConductorBound.conductor_dvd X.val.field hC hr hd he⟩

end Feit.QuadraticBaseExtensionConductor
