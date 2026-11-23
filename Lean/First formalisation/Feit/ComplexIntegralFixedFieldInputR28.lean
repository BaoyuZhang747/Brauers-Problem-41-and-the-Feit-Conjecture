import Feit.OrdinaryCharacterIntegralValues

/-! A precise established field-theory input, independent of any group or
character: an algebraic integer in C fixed by every automorphism over an
arbitrary rational intermediate field belongs to that field. This is the
characteristic-zero fixed-element theorem plus extension of embeddings to C.
No finite-degree restriction is put on the intermediate field. The source
registration supplies this universal background; no inhabitant is asserted
here. The character consumer reuses already proved integral character values. -/

noncomputable section
namespace Feit.ComplexIntegralFixedFieldInputR28

structure IntegralFixedElementInput : Prop where
  mem_of_fixed : ∀ (K : IntermediateField ℚ ℂ) (z : ℂ), IsIntegral ℤ z →
    (∀ sigma : ℂ ≃+* ℂ, (∀ x : K, sigma (x : ℂ) = x) → sigma z = z) → z ∈ K

variable {G : Type*} [Group G] [Finite G]

/-- The SAME actual character values generate a subfield of arbitrary K.
All coefficient fixedness is proved upstream; it is not a cited character
containment premise. -/
theorem character_field_le (input : IntegralFixedElementInput)
    (chi : Irr G) (K : IntermediateField ℚ ℂ)
    (hfix : ∀ sigma : ℂ ≃+* ℂ, (∀ x : K, sigma (x : ℂ) = x) →
      ∀ g : G, sigma (chi g) = chi g) : chi.field ≤ K := by
  apply characterField_le_iff.mpr
  intro g
  exact input.mem_of_fixed K (chi g) (chi.value_isIntegral g)
    (fun sigma hs => hfix sigma hs g)

end Feit.ComplexIntegralFixedFieldInputR28
