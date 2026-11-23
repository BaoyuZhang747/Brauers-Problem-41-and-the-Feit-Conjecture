import Feit.ConductorWidthGalois
import Feit.ConductorWidthFields
import Feit.LinearCharacters

/-! # Rationality of a uniquely sized constituent of a Galois-fixed character

Occurrence is preserved by entrywise scalar extension of the actual
representation matrices and their Hom spaces. No Brauer-realisation input
or commutation of arbitrary complex automorphisms with conjugation is used.
The caller supplies an actual occurrence and the proved degree uniqueness.
-/

noncomputable section
namespace Feit.ConductorWidthUnitaryRestrictUnique
open ConductorWidthGalois ConductorWidth

variable {G m : Type*} [Group G] [Finite G] [Fintype m] [DecidableEq m]
  (R : Representation ℂ G (m → ℂ)) (χ : OrdinaryIrreducibleCharacter G)

theorem conjugate_pairing (τ : ℂ ≃+* ℂ) :
    characterInnerProduct (complexConjugate χ τ).character
      (coordinateScalarExtension τ.toRingHom R).character =
        characterInnerProduct χ.character R.character := by
  letI : Fintype G := Fintype.ofFinite G
  change characterInnerProduct (coordinateScalarExtension τ.toRingHom χ.representation).character
      (coordinateScalarExtension τ.toRingHom R).character =
        characterInnerProduct χ.representation.character R.character
  rw [characterInnerProduct_eq_finrank, characterInnerProduct_eq_finrank,
    finrank_intertwiningMap_map]

theorem unique_degree_fixed (τ : ℂ ≃+* ℂ)
    (hR : ∀ g, τ (R.character g) = R.character g)
    (hχ : characterInnerProduct χ.character R.character ≠ 0)
    (hu : ∀ ψ : OrdinaryIrreducibleCharacter G, ψ.degree = χ.degree →
      characterInnerProduct ψ.character R.character ≠ 0 → ψ.character = χ.character) :
    ∀ g, τ (χ.character g) = χ.character g := by
  have htrace : (coordinateScalarExtension τ.toRingHom R).character = R.character := by
    funext g
    rw [coordinateScalarExtension_character]
    exact hR g
  have hp := conjugate_pairing R χ τ
  rw [htrace] at hp
  have hψ : (complexConjugate χ τ).character = χ.character :=
    hu (complexConjugate χ τ) rfl (by rwa [hp])
  intro g
  exact (complexConjugate_character χ τ g).symm.trans (congrFun hψ g)

theorem unique_degree_rational
    (hR : ∀ τ : ℂ ≃+* ℂ, ∀ g, τ (R.character g) = R.character g)
    (hχ : characterInnerProduct χ.character R.character ≠ 0)
    (hu : ∀ ψ : OrdinaryIrreducibleCharacter G, ψ.degree = χ.degree →
      characterInnerProduct ψ.character R.character ≠ 0 → ψ.character = χ.character) :
    ∀ g, ∃ r : ℚ, χ.character g = (r : ℂ) := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  intro g
  have hm : value χ g ∈ (⊥ : IntermediateField ℚ χ.field) := by
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro σ
    obtain ⟨τ, hτ⟩ := exists_extension (L := ℂ) σ.toRingEquiv
    apply Subtype.ext
    exact (hτ (value χ g)).symm.trans (unique_degree_fixed R χ τ (hR τ) hχ hu g)
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hm
  refine ⟨r, ?_⟩
  have hc := congrArg (fun a : χ.field => (a : ℂ)) hr
  exact hc.symm

theorem unique_degree_field_eq_bot
    (hR : ∀ τ : ℂ ≃+* ℂ, ∀ g, τ (R.character g) = R.character g)
    (hχ : characterInnerProduct χ.character R.character ≠ 0)
    (hu : ∀ ψ : OrdinaryIrreducibleCharacter G, ψ.degree = χ.degree →
      characterInnerProduct ψ.character R.character ≠ 0 → ψ.character = χ.character) :
    χ.field = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply characterField_le_iff.mpr
  intro g
  obtain ⟨r, hr⟩ := unique_degree_rational R χ hR hχ hu g
  rw [hr]
  exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem r

end Feit.ConductorWidthUnitaryRestrictUnique
