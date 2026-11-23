import Feit.CyclotomicRootExclusion

/-! The finite coefficient-fixedness conclusion in the canonical extension
argument gives literal containment of complex value fields. This module does
not assume or construct an extension character; it supplies the field step
after the character/torsor construction proves fixedness. -/

noncomputable section
namespace Feit.CanonicalExtensionField

/-- All relative coefficient automorphisms fix the values exactly when
the actual complex value field is contained in K. -/
theorem characterField_le_iff_fixed {X : Type*} (f : X → ℂ)
    (K : IntermediateField ℚ ℂ) {m : ℕ} (hm : 0 < m)
    (hK : K ≤ cyclotomicField m) (hf : characterField f ≤ cyclotomicField m) :
    characterField f ≤ K ↔
      ∀ σ : (IntermediateField.restrict hK).fixingSubgroup, ∀ x,
        σ.val (characterInField f hf x) = characterInField f hf x := by
  let : NeZero m := ⟨hm.ne'⟩
  have hmem := @CyclotomicRootExclusion.mem_iff_relative_fixed
    ℚ (cyclotomicField m) _ _ _ _ (cyclotomicField_isGalois m)
    (IntermediateField.restrict hK)
  rw [characterField_le_iff]
  constructor
  · intro h σ x
    exact (hmem _).mp ((IntermediateField.mem_restrict hK _).mpr (h x)) σ
  · intro h x
    exact (IntermediateField.mem_restrict hK _).mp ((hmem _).mpr (fun σ => h σ x))

/-- A fixed extension has the same value field as its prescribed restriction
when that restriction already generates K. -/
theorem characterField_eq_of_restriction_fixed {X Y : Type*}
    (f : X → ℂ) (g : Y → ℂ) (ι : Y → X) (hres : ∀ y, f (ι y) = g y)
    {m : ℕ} (hm : 0 < m) (hg : characterField g ≤ cyclotomicField m)
    (hf : characterField f ≤ cyclotomicField m)
    (hfix : ∀ σ : (IntermediateField.restrict hg).fixingSubgroup, ∀ x,
      σ.val (characterInField f hf x) = characterInField f hf x) :
    characterField f = characterField g := by
  apply le_antisymm ((characterField_le_iff_fixed f (characterField g) hm hg hf).mpr hfix)
  rw [← show f ∘ ι = g from funext hres]
  exact characterField_comp_le f ι

end Feit.CanonicalExtensionField
