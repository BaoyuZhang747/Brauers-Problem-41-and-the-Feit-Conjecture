import Feit.ConductorWidthGaloisExtension
import Feit.CyclotomicGaloisIrreducibility

/-!
# Unconditional Galois conjugates of ordinary irreducible characters

The complex matrices themselves are transported by a field automorphism.
No Brauer-realisation input or literature assumption is a parameter.
-/

noncomputable section

namespace Feit.ConductorWidthGalois

variable {G : Type*} [Group G] [Finite G]

private theorem scalarExtension_id (χ : OrdinaryIrreducibleCharacter G) :
    coordinateScalarExtension (RingHom.id ℂ) χ.representation = χ.representation := by
  ext g
  simp [coordinateScalarExtension]

/-- Transport of an actual irreducible representation by any complex-field automorphism. -/
def complexConjugate (χ : OrdinaryIrreducibleCharacter G) (τ : ℂ ≃+* ℂ) :
    OrdinaryIrreducibleCharacter G where
  dimension := χ.degree
  representation := coordinateScalarExtension τ.toRingHom χ.representation
  irreducible := by
    letI : Representation.IsIrreducible χ.representation := χ.irreducible
    letI : Representation.IsIrreducible
        (coordinateScalarExtension (RingHom.id ℂ) χ.representation) := by
      rw [scalarExtension_id]
      infer_instance
    exact coordinateScalarExtension_irreducible_of_embedding
      (RingHom.id ℂ) τ.toRingHom χ.representation

@[simp] theorem complexConjugate_character (χ : OrdinaryIrreducibleCharacter G)
    (τ : ℂ ≃+* ℂ) (g : G) :
    (complexConjugate χ τ).character g = τ (χ.character g) :=
  coordinateScalarExtension_character _ _ _

/-- The actual character value viewed in its generated field. -/
def value (χ : OrdinaryIrreducibleCharacter G) (g : G) : χ.field :=
  ⟨χ.character g, mem_characterField χ.character g⟩

/-- Every automorphism of the character field produces an actual ordinary
irreducible character with the prescribed conjugated values. -/
theorem exists_conjugate (χ : OrdinaryIrreducibleCharacter G)
    (σ : χ.field ≃ₐ[ℚ] χ.field) :
    ∃ ψ : OrdinaryIrreducibleCharacter G,
      ∀ g : G, ψ.character g = (σ (value χ g) : ℂ) := by
  obtain ⟨τ, hτ⟩ := exists_extension (L := ℂ) σ.toRingEquiv
  refine ⟨complexConjugate χ τ, ?_⟩
  intro g
  rw [complexConjugate_character]
  exact hτ (value χ g)

/-- A chosen actual Galois-conjugate representation; character values are canonical. -/
def conjugate (χ : OrdinaryIrreducibleCharacter G)
    (σ : χ.field ≃ₐ[ℚ] χ.field) : OrdinaryIrreducibleCharacter G :=
  Classical.choose (exists_conjugate χ σ)

@[simp] theorem conjugate_character (χ : OrdinaryIrreducibleCharacter G)
    (σ : χ.field ≃ₐ[ℚ] χ.field) (g : G) :
    (conjugate χ σ).character g = (σ (value χ g) : ℂ) :=
  Classical.choose_spec (exists_conjugate χ σ) g

/-- The automorphism is determined by its action on the generating character values. -/
theorem orbit_injective (χ : OrdinaryIrreducibleCharacter G) :
    Function.Injective (fun σ : χ.field ≃ₐ[ℚ] χ.field =>
      fun g : G => (σ (value χ g) : ℂ)) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext ℚ
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  apply Subtype.ext
  exact congrFun h g

end Feit.ConductorWidthGalois
