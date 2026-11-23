import Feit.ConductorWidthCodeWidths
import Feit.ConductorWidthFields

/-! # The exact set of individual value conductors

Zero values contribute conductor one, represented by the zero codeword.
Every codeword product occurs at a nonzero actual character value.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open Monomial

universe u
theorem code_value_conductors {n : ℕ} (A : Fin n → Type u)
    [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (π : ∀ i, A i →* Multiplicative (ZMod 2))
    (B : Submodule (ZMod 2) (Fin n → ZMod 2))
    (η : ∀ i, OrdinaryIrreducibleCharacter (A i)) (z : Fin n → ℂ)
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧ (η i).character a ≠ 0)
    (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ)) :
    Set.range (fun g : codeSubgroup A π B =>
      conductor (valueField (codeOrdinary A π B η hη).character g)) =
      Set.range (fun b : B => Code.supportProduct p b.val) := by
  apply Set.Subset.antisymm
  · rintro c ⟨g, rfl⟩
    obtain ⟨r, hr⟩ := values_rational_multiple A π B η z hv g
    rw [codeOrdinary_character]
    by_cases hr0 : r = 0
    · refine ⟨0, ?_⟩
      change Code.supportProduct p (0 : B).val =
        conductor (IntermediateField.adjoin ℚ {(codeRepresentation A π B η).character g})
      rw [hr, hr0, Rat.cast_zero, zero_mul, IntermediateField.adjoin_zero, conductor_bot]
      simp [Code.supportProduct]
    · refine ⟨(label A π B g).toAdd, ?_⟩
      change Code.supportProduct p _ =
        conductor (IntermediateField.adjoin ℚ {(codeRepresentation A π B η).character g})
      rw [hr, adjoin_rational_mul r hr0]
      exact (binaryProduct_conductor z p hp hinj hmem hirr _).symm
  · rintro c ⟨b, rfl⟩
    obtain ⟨g, _, hg⟩ := each_label_valueField A π B η z hv ho b
    refine ⟨g, ?_⟩
    change conductor (valueField (codeOrdinary A π B η hη).character g) = Code.supportProduct p b.val
    rw [codeOrdinary_character, hg]
    exact binaryProduct_conductor z p hp hinj hmem hirr b.val

end Feit.ConductorWidth.CodeProduct
