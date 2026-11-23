import Feit.CanonicalExtensionField
import Feit.CyclotomicClosureRootExclusion

/-! Closure coefficient fixedness implies the actual value-field containment,
by extending individual finite relative automorphisms. -/

noncomputable section
namespace Feit.CanonicalExtensionField

theorem characterField_le_of_closure_fixed {X : Type*} (f : X → ℂ)
    (K : IntermediateField ℚ ℂ) {m : ℕ} (hm : 0 < m)
    (hK : K ≤ cyclotomicField m) (hf : characterField f ≤ cyclotomicField m)
    (hfix : ∀ τ : (IntermediateField.restrict
        (hK.trans (cyclotomicField_le_closure hm))).fixingSubgroup, ∀ x,
      τ.val (characterInField f (hf.trans (cyclotomicField_le_closure hm)) x) =
        characterInField f (hf.trans (cyclotomicField_le_closure hm)) x) :
    characterField f ≤ K := by
  apply (characterField_le_iff_fixed f K hm hK hf).mpr
  intro σ x
  obtain ⟨τ, hext⟩ := CyclotomicClosureRootExclusion.exists_relative_extension K hm hK σ
  apply (IntermediateField.inclusion (cyclotomicField_le_closure hm)).injective
  exact (hext (characterInField f hf x)).symm.trans (hfix τ x)

theorem characterField_eq_of_restriction_closure_fixed {X Y : Type*}
    (f : X → ℂ) (g : Y → ℂ) (ι : Y → X) (hres : ∀ y, f (ι y) = g y)
    {m : ℕ} (hm : 0 < m) (hg : characterField g ≤ cyclotomicField m)
    (hf : characterField f ≤ cyclotomicField m)
    (hfix : ∀ τ : (IntermediateField.restrict
        (hg.trans (cyclotomicField_le_closure hm))).fixingSubgroup, ∀ x,
      τ.val (characterInField f (hf.trans (cyclotomicField_le_closure hm)) x) =
        characterInField f (hf.trans (cyclotomicField_le_closure hm)) x) :
    characterField f = characterField g := by
  apply le_antisymm (characterField_le_of_closure_fixed f (characterField g) hm hg hf hfix)
  rw [← show f ∘ ι = g from funext hres]
  exact characterField_comp_le f ι

end Feit.CanonicalExtensionField
