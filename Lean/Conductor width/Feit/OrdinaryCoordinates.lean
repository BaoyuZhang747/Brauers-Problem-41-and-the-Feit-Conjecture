import Feit.MatchedTensorNormal

/-!
# Ordinary characters from arbitrary finite-dimensional complex realisations

Choosing a finite basis gives actual coordinate matrices. Conjugation preserves
the trace and irreducibility, so an irreducible tensor realisation yields the
ordinary-character structure without assuming that it is already in Fin coordinates.
-/

noncomputable section
namespace Feit

variable {G W : Type*} [Group G] [Finite G]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def representationInCoordinates (ρ : Representation ℂ G W) :
    Representation ℂ G (Fin (Module.finrank ℂ W) → ℂ) :=
  ((Module.finBasis ℂ W).equivFun.conjAlgEquiv ℂ).toMonoidHom.comp ρ

omit [Finite G] in
theorem representationInCoordinates_character (ρ : Representation ℂ G W) :
    (representationInCoordinates ρ).character = ρ.character := by
  funext g
  exact LinearMap.trace_conj' (ρ g) (Module.finBasis ℂ W).equivFun

theorem representationInCoordinates_irreducible (ρ : Representation ℂ G W)
    (hρ : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (representationInCoordinates ρ) := by
  let := hρ
  exact MatchedTensorNormal.isIrreducible_of_character_eq ρ (representationInCoordinates ρ)
    (representationInCoordinates_character ρ).symm

def OrdinaryIrreducibleCharacter.ofRepresentation (ρ : Representation ℂ G W)
    (hρ : Representation.IsIrreducible ρ) : OrdinaryIrreducibleCharacter G where
  dimension := Module.finrank ℂ W
  representation := representationInCoordinates ρ
  irreducible := representationInCoordinates_irreducible ρ hρ

@[simp] theorem OrdinaryIrreducibleCharacter.ofRepresentation_character
    (ρ : Representation ℂ G W) (hρ : Representation.IsIrreducible ρ) :
    (OrdinaryIrreducibleCharacter.ofRepresentation ρ hρ).character = ρ.character :=
  representationInCoordinates_character ρ

@[simp] theorem OrdinaryIrreducibleCharacter.ofRepresentation_degree
    (ρ : Representation ℂ G W) (hρ : Representation.IsIrreducible ρ) :
    (OrdinaryIrreducibleCharacter.ofRepresentation ρ hρ).degree = Module.finrank ℂ W := rfl

end Feit
