import Feit.ConductorWidthUnitarySmallFacts
import Feit.ConductorWidthSympNorm
import Feit.ConductorWidthPrimitiveFaithful

/-! Canonical symplectic normalization may relabel GU3 scalar components.
Its restriction on the original SU3 is nevertheless literally the previous
representation. A degree-q(q-1) constituent of that canonical restriction
therefore has exactly the previously constructed small SU3 character.
No equality of central labels is asserted. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil

variable (q : ℕ) [Fact q.Prime] (hq : Admissible q)

theorem canonicalSU_character :
    (fun s : SU3 q => (sympWeilRepresentation q hq).character
      (unitarySymp q (specialInclusion q s))) =
    (fun s : SU3 q => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) := by
  funext s
  change LinearMap.trace ℂ _ (sympWeilRepresentation q hq
      (unitarySymp q (specialInclusion q s))) = _
  rw [sympWeilRestriction_special]
  rfl

theorem canonical_small_character_eq (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hd : χ.degree = q * (q - 1))
    (hocc : characterInnerProduct χ.character
      (fun s => (sympWeilRepresentation q hq).character
        (unitarySymp q (specialInclusion q s))) ≠ 0) :
    χ.character = (smallSUCharacter q hq).character := by
  apply smallSU_unique_degree q hq χ hd
  rwa [canonicalSU_character] at hocc

theorem canonical_small_properties (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hd : χ.degree = q * (q - 1))
    (hocc : characterInnerProduct χ.character
      (fun s => (sympWeilRepresentation q hq).character
        (unitarySymp q (specialInclusion q s))) ≠ 0) :
    (∀ s, ∃ r : ℚ, χ.character s = (r : ℂ)) ∧ χ.field = ⊥ ∧
      Function.Injective χ.representation ∧ χ.IsPrimitive := by
  have he := canonical_small_character_eq q hq χ hd hocc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he]
    exact smallSU_rational q hq
  · exact (OrdinaryIrreducibleCharacter.field_eq_of_character_eq he).trans (smallSU_field q hq)
  · obtain ⟨e⟩ := OrdinaryIrreducibleCharacter.nonempty_equiv_of_character_eq he.symm
    exact ConductorWidth.representation_injective_of_equiv e (smallSU_faithful q hq)
  · rintro ⟨H, hH, ψ, hψ⟩
    exact smallSU_primitive q hq ⟨H, hH, ψ, he.symm.trans hψ⟩

end Feit.ConductorWidthUnitary
