import Feit.ConductorWidthMonomialConductor

/-! # Identification of the constructed character's literal value field

Both inclusions use the proved trace formula and its actual group-element
witnesses. The Gauss-product field is not an input to the construction.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p)) (B : Submodule Code.F₂ (I → Code.F₂))

theorem primeCode_characterField_eq_gaussProductField (hodd : ∀ i, p i ≠ 2) :
    characterField (primeCodeCharacter p B) = IntermediateField.adjoin ℚ
      (Set.range fun b : B => binaryProduct (gaussFactor p hcop) (b : I → Code.F₂)) := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro g
    obtain ⟨s, r, hr⟩ := every_character_value p hcop B hodd g
    rw [hr]
    apply mul_mem
    · exact (IntermediateField.adjoin ℚ _).algebraMap_mem r
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self s.toAdd)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨b, rfl⟩
    obtain ⟨g, r, hr, hg⟩ := every_codeword_occurs p hcop B hodd (Multiplicative.ofAdd b)
    have hmem := mem_characterField (primeCodeCharacter p B) g
    rw [hg] at hmem
    have h := (characterField (primeCodeCharacter p B)).div_mem hmem
      ((characterField (primeCodeCharacter p B)).algebraMap_mem r)
    simpa [hr] using h

end Feit.ConductorWidth.Monomial
