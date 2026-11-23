import Feit.ConductorWidthTraceGeneration
import Feit.ConductorWidthTraceCyclic

/-! # Universal upper bounds for actual ordinary irreducible characters

This records all three inequalities from the upper-bound part of Theorem A.
The sharp primitive examples in that theorem are a separate construction.
-/

noncomputable section
namespace Feit.ConductorWidthTrace

open ConductorWidth

variable {G : Type*} [Group G] [Finite G]

/-- Every ordinary irreducible character of a finite group satisfies the
three conductor-width and field-generation upper bounds, without reference
inputs or a substitute model of its character values. -/
theorem universal_upper_bounds (χ : OrdinaryIrreducibleCharacter G) :
    cyclicWidth χ.character ≤ width χ.character ∧
      width χ.character ≤ Nat.log2 ((characterConductor χ.character).primeFactors.card + 1) ∧
      fieldWidth χ.character ≤ galoisGeneratorNumber χ :=
  ⟨cyclicWidth_le_width χ.character χ.hasCyclotomicConductor,
    width_le_log2 χ, fieldWidth_le_galoisGeneratorNumber χ⟩

end Feit.ConductorWidthTrace
