import Feit.BrauerRealisation
import Feit.ExternalTensor

/-!
# Irreducibility under a change of coefficient-field embedding

The actual finite-coordinate Hom-space dimension is unchanged by a field
embedding. Complex semisimplicity therefore transports irreducibility between
two embeddings of the same coefficient field. In particular a cyclotomic
coefficient automorphism gives an actual ordinary irreducible character.
No extension of that automorphism to the complex numbers is used.
-/

noncomputable section

namespace Feit

section Embeddings

variable {K G m : Type*} [Field K] [Group G] [Finite G]
  [Fintype m] [DecidableEq m]

/-- Complex irreducibility is independent of the chosen embedding of the
given coefficient field for a representation already realised over that field. -/
theorem coordinateScalarExtension_irreducible_of_embedding
    (ι τ : K →+* ℂ) (R : Representation K G (m → K))
    [Representation.IsIrreducible (coordinateScalarExtension ι R)] :
    Representation.IsIrreducible (coordinateScalarExtension τ R) := by
  letI : Fintype G := Fintype.ofFinite G
  haveI : Nontrivial (coordinateScalarExtension ι R).asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (coordinateScalarExtension ι R).asModule
  haveI : Nontrivial (m → ℂ) :=
    (coordinateScalarExtension ι R).asModuleEquiv.symm.toEquiv.nontrivial
  apply irreducible_of_finrank_intertwining_self_eq_one
  calc
    Module.finrank ℂ (Representation.IntertwiningMap
        (coordinateScalarExtension τ R) (coordinateScalarExtension τ R)) =
        Module.finrank K (Representation.IntertwiningMap R R) :=
      finrank_intertwiningMap_map τ R R
    _ = Module.finrank ℂ (Representation.IntertwiningMap
        (coordinateScalarExtension ι R) (coordinateScalarExtension ι R)) :=
      (finrank_intertwiningMap_map ι R R).symm
    _ = 1 := Representation.IsIrreducible.finrank_intertwiningMap_self _

end Embeddings

namespace CyclotomicCharacterRealisation

variable {G : Type*} [Group G] [Finite G]
  {χ : OrdinaryIrreducibleCharacter G} (R : CyclotomicCharacterRealisation χ)

/-- The complex extension of the supplied actual realization is irreducible. -/
theorem scalarExtension_irreducible :
    Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype R.representation) := by
  letI : Representation.IsIrreducible χ.representation := χ.irreducible
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  let E := LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule χ.representation
      (coordinateScalarExtension cyclotomicClosure.subtype R.representation)
      R.equivalence.toIntertwiningMap) R.equivalence.bijective
  exact IsSimpleModule.congr E.symm

/-- The actual ordinary irreducible character obtained by applying a rational
automorphism to the given cyclotomic matrix coefficients. -/
def coefficientConjugate (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    OrdinaryIrreducibleCharacter G where
  dimension := χ.degree
  representation := coordinateScalarExtension
    (cyclotomicClosure.subtype.comp σ.toRingHom) R.representation
  irreducible := by
    letI := R.scalarExtension_irreducible
    exact coordinateScalarExtension_irreducible_of_embedding cyclotomicClosure.subtype
      (cyclotomicClosure.subtype.comp σ.toRingHom) R.representation

@[simp]
theorem coefficientConjugate_degree (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (R.coefficientConjugate σ).degree = χ.degree := rfl

/-- The transformed character is literally the transformed trace over the
coefficient field, followed by its fixed inclusion in the complex numbers. -/
theorem coefficientConjugate_character (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (g : G) :
    (R.coefficientConjugate σ).character g = (σ (R.representation.character g) : ℂ) :=
  coordinateScalarExtension_character _ _ _

/-- The transformed trace does not depend on the chosen cyclotomic realization
of the prescribed original character. -/
theorem coefficientConjugate_character_independent
    (S : CyclotomicCharacterRealisation χ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (R.coefficientConjugate σ).character = (S.coefficientConjugate σ).character := by
  funext g
  rw [R.coefficientConjugate_character, S.coefficientConjugate_character]
  have h : R.representation.character g = S.representation.character g := by
    apply Subtype.ext
    exact (R.affords g).trans (S.affords g).symm
  rw [h]

/-- The identity coefficient automorphism recovers the prescribed trace. -/
theorem coefficientConjugate_refl_character :
    (R.coefficientConjugate (AlgEquiv.refl : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)).character =
      χ.character := by
  funext g
  rw [R.coefficientConjugate_character]
  exact R.affords g

end CyclotomicCharacterRealisation

namespace OrdinaryIrreducibleCharacter

variable {G : Type*} [Group G] [Finite G]

/-- The same actual ordinary character construction for arbitrary `χ`,
conditional only on the explicit published Brauer-realization input. -/
def coefficientConjugate (h : BrauerRealisationInput G) (χ : OrdinaryIrreducibleCharacter G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : OrdinaryIrreducibleCharacter G :=
  (h.realise χ).coefficientConjugate σ

theorem coefficientConjugate_character (h : BrauerRealisationInput G)
    (χ : OrdinaryIrreducibleCharacter G) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (g : G) :
    (χ.coefficientConjugate h σ).character g =
      (σ ((h.realise χ).representation.character g) : ℂ) :=
  (h.realise χ).coefficientConjugate_character σ g

end OrdinaryIrreducibleCharacter
end Feit
