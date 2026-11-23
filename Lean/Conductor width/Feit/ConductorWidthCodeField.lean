import Feit.ConductorWidthCodeValues

/-! # The literal character field of the parity-code construction -/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open Monomial

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))
  (η : ∀ i, OrdinaryIrreducibleCharacter (A i)) (z : Fin n → ℂ)

theorem code_characterField
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (η i).character a ≠ 0) :
    characterField (codeRepresentation A π B η).character =
      IntermediateField.adjoin ℚ (Set.range fun b : B => binaryProduct z b.val) := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro g
    obtain ⟨r, hr⟩ := values_rational_multiple A π B η z hv g
    rw [hr]
    apply mul_mem
    · exact (IntermediateField.adjoin ℚ _).algebraMap_mem r
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (label A π B g).toAdd)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨b, rfl⟩
    obtain ⟨g, _, r, hr, hg⟩ := each_label_nonzero A π B η z hv ho b
    have hm := mem_characterField (codeRepresentation A π B η).character g
    rw [hg] at hm
    have h := (characterField (codeRepresentation A π B η).character).div_mem hm
      ((characterField (codeRepresentation A π B η).character).algebraMap_mem r)
    simpa [hr] using h

theorem codeOrdinary_characterField
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (η i).character a ≠ 0) :
    characterField (codeOrdinary A π B η hη).character =
      IntermediateField.adjoin ℚ (Set.range fun b : B => binaryProduct z b.val) := by
  rw [codeOrdinary_character]
  exact code_characterField A π B η z hv ho

end Feit.ConductorWidth.CodeProduct
