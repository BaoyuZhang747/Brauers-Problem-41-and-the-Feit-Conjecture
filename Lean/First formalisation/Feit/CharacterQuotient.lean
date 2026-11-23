import Feit.CharacterTransport
import Feit.ElementOrders

/-!
# The faithful quotient of an ordinary irreducible representation

The representation factors through its actual kernel, without changing the
coordinate space, character values, degree, field, or conductor. Element-order
witnesses in the quotient lift to the original finite group after taking a
power. These are reusable reduction facts; no primitivity-transport or complete
primitive-reduction theorem is claimed here.
-/

noncomputable section

namespace Feit

universe u v

/-- An exact order witness in a surjective image lifts to the original finite
group by choosing a preimage and then taking the required divisor-order power. -/
theorem HasElementOrder.of_surjective {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite G] (f : G →* H) (hf : Function.Surjective f)
    {n : ℕ} (hn : HasElementOrder H n) : HasElementOrder G n := by
  obtain ⟨h, hh⟩ := hn
  obtain ⟨g, rfl⟩ := hf h
  have hdiv : n ∣ orderOf g := by
    rw [← hh]
    exact orderOf_map_dvd f g
  exact (show HasElementOrder G (orderOf g) from ⟨g, rfl⟩).of_dvd hdiv

theorem HasElementOrder.of_quotient {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {n : ℕ} (hn : HasElementOrder (G ⧸ N) n) :
    HasElementOrder G n :=
  hn.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

namespace OrdinaryIrreducibleCharacter

variable {G : Type u} [Group G]

/-- The actual subgroup on which the retained representation is the identity. -/
abbrev representationKernel (χ : OrdinaryIrreducibleCharacter G) : Subgroup G :=
  χ.representation.ker

@[simp] theorem mem_representationKernel (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    g ∈ χ.representationKernel ↔ χ.representation g = 1 := Iff.rfl

/-- The representation of the quotient by the representation kernel, on
exactly the original coordinate space. -/
def kernelQuotientRepresentation (χ : OrdinaryIrreducibleCharacter G) :
    Representation ℂ (G ⧸ χ.representationKernel) (Fin χ.dimension → ℂ) :=
  QuotientGroup.lift χ.representationKernel χ.representation le_rfl

@[simp] theorem kernelQuotientRepresentation_mk
    (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    χ.kernelQuotientRepresentation (QuotientGroup.mk' χ.representationKernel g) =
      χ.representation g := rfl

@[simp] theorem kernelQuotientRepresentation_comp
    (χ : OrdinaryIrreducibleCharacter G) :
    χ.kernelQuotientRepresentation.comp (QuotientGroup.mk' χ.representationKernel) =
      χ.representation := rfl

theorem kernelQuotientRepresentation_irreducible (χ : OrdinaryIrreducibleCharacter G) :
    Representation.IsIrreducible χ.kernelQuotientRepresentation := by
  apply (isIrreducible_comp_iff_of_surjective χ.kernelQuotientRepresentation
    (QuotientGroup.mk' χ.representationKernel)
    (QuotientGroup.mk'_surjective χ.representationKernel)).mp
  exact χ.irreducible

/-- Faithfulness is proved from the kernel quotient; it is not an additional
hypothesis on the original representation. -/
theorem kernelQuotientRepresentation_injective (χ : OrdinaryIrreducibleCharacter G) :
    Function.Injective χ.kernelQuotientRepresentation :=
  (QuotientGroup.injective_lift_iff χ.representationKernel χ.representation le_rfl).mpr rfl

/-- The faithful ordinary irreducible character of the actual quotient group. -/
def faithfulQuotient (χ : OrdinaryIrreducibleCharacter G) :
    OrdinaryIrreducibleCharacter (G ⧸ χ.representationKernel) where
  dimension := χ.dimension
  representation := χ.kernelQuotientRepresentation
  irreducible := χ.kernelQuotientRepresentation_irreducible

@[simp] theorem faithfulQuotient_degree (χ : OrdinaryIrreducibleCharacter G) :
    χ.faithfulQuotient.degree = χ.degree := rfl

theorem faithfulQuotient_injective (χ : OrdinaryIrreducibleCharacter G) :
    Function.Injective χ.faithfulQuotient.representation :=
  χ.kernelQuotientRepresentation_injective

@[simp] theorem faithfulQuotient_representationKernel (χ : OrdinaryIrreducibleCharacter G) :
    χ.faithfulQuotient.representationKernel = ⊥ :=
  MonoidHom.ker_eq_bot _ χ.faithfulQuotient_injective

@[simp] theorem faithfulQuotient_character_mk
    (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    χ.faithfulQuotient.character (QuotientGroup.mk' χ.representationKernel g) =
      χ.character g := rfl

/-- Pullback recovers the exact retained representation and character data,
not merely an equivalent realization. -/
@[simp] theorem faithfulQuotient_pullback (χ : OrdinaryIrreducibleCharacter G) :
    χ.faithfulQuotient.pullback (QuotientGroup.mk' χ.representationKernel)
      (QuotientGroup.mk'_surjective χ.representationKernel) = χ := by
  cases χ
  rfl

@[simp] theorem faithfulQuotient_field (χ : OrdinaryIrreducibleCharacter G) :
    χ.faithfulQuotient.field = χ.field := by
  have h := characterField_comp_eq_of_surjective χ.faithfulQuotient.character
    (QuotientGroup.mk' χ.representationKernel)
    (QuotientGroup.mk'_surjective χ.representationKernel)
  exact h.symm

@[simp] theorem faithfulQuotient_conductor (χ : OrdinaryIrreducibleCharacter G) :
    conductor χ.faithfulQuotient.field = conductor χ.field :=
  congrArg conductor χ.faithfulQuotient_field

@[simp] theorem faithfulQuotient_characterConductor (χ : OrdinaryIrreducibleCharacter G) :
    characterConductor χ.faithfulQuotient.character = characterConductor χ.character :=
  χ.faithfulQuotient_conductor

/-- The faithful quotient's conductor-order witness gives the original
character's conductor-order witness in the original finite group. -/
theorem hasElementOrder_of_faithfulQuotient [Finite G]
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : HasElementOrder (G ⧸ χ.representationKernel)
      (conductor χ.faithfulQuotient.field)) :
    HasElementOrder G (conductor χ.field) := by
  rw [← χ.faithfulQuotient_conductor]
  exact hχ.of_quotient χ.representationKernel

end OrdinaryIrreducibleCharacter

end Feit
