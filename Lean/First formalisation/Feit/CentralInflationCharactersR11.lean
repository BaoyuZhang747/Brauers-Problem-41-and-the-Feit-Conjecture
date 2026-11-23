import Feit.CentralInflationSupplementR11
import Feit.CharacterTransport
import Feit.CharacterTypes

/-! Literal irreducible restrictions and their surjective inflations for
cla:central-inflation. The original lower character field is unchanged. -/

noncomputable section
namespace Feit.CentralInflationCharactersR11

open CentralInflationGeometryR11 CentralInflationSupplementR11

variable {N : Type*} [Group N] (A : Subgroup (MulAut N))
  (hA : ∀ n : N, MulAut.conj n ∈ A) (U : Subgroup A)
  (X : Irr A) (Y : Irr U)

/-- The original restriction of X to the actual inner subgroup. -/
def upperRestriction
    (hX : Representation.IsIrreducible
      (X.realization.representation.comp (innerSubgroup A hA).subtype)) :
    OrdinaryIrreducibleCharacter (innerSubgroup A hA) where
  dimension := X.realization.dimension
  representation := X.realization.representation.comp (innerSubgroup A hA).subtype
  irreducible := hX

/-- The original restriction of Y to the literal intersection inside A. -/
def lowerRestriction
    (hY : Representation.IsIrreducible
      (Y.realization.representation.comp
        (Subgroup.inclusion (inf_le_right : innerSubgroup A hA ⊓ U ≤ U)))) :
    OrdinaryIrreducibleCharacter (innerSubgroup A hA ⊓ U : Subgroup A) where
  dimension := Y.realization.dimension
  representation := Y.realization.representation.comp
    (Subgroup.inclusion (inf_le_right : innerSubgroup A hA ⊓ U ≤ U))
  irreducible := hY

/-- Inflation to the original abstract group N through its actual inner map. -/
def inflatedCharacter
    (hX : Representation.IsIrreducible
      (X.realization.representation.comp (innerSubgroup A hA).subtype)) :
    OrdinaryIrreducibleCharacter N :=
  (upperRestriction A hA X hX).pullback (innerMap A hA).rangeRestrict
    (innerMap A hA).rangeRestrict_surjective

/-- The lower character on the actual intersection in N semidirect A. -/
def intersectionCharacter
    (hY : Representation.IsIrreducible
      (Y.realization.representation.comp
        (Subgroup.inclusion (inf_le_right : innerSubgroup A hA ⊓ U ≤ U)))) :
    OrdinaryIrreducibleCharacter (normal A ⊓ lower A hA U : Subgroup (Ambient A)) :=
  (lowerRestriction A hA U Y hY).pullback (intersectionMap A hA U)
    (intersectionMap_surjective A hA U)

@[simp] theorem inflatedCharacter_apply
    (hX : Representation.IsIrreducible
      (X.realization.representation.comp (innerSubgroup A hA).subtype)) (n : N) :
    (inflatedCharacter A hA X hX).character n = X (innerMap A hA n) := by
  change X.realization.character (innerMap A hA n) = _
  exact congrFun X.realization_character _

@[simp] theorem inflatedCharacter_field
    (hX : Representation.IsIrreducible
      (X.realization.representation.comp (innerSubgroup A hA).subtype)) :
    (inflatedCharacter A hA X hX).field = (upperRestriction A hA X hX).field :=
  OrdinaryIrreducibleCharacter.pullback_field _ _ _

@[simp] theorem intersectionCharacter_apply
    (hY : Representation.IsIrreducible
      (Y.realization.representation.comp
        (Subgroup.inclusion (inf_le_right : innerSubgroup A hA ⊓ U ≤ U))))
    (m : (normal A ⊓ lower A hA U : Subgroup (Ambient A))) :
    (intersectionCharacter A hA U Y hY).character m =
      Y (lowerMap A hA U ⟨(m : Ambient A), m.property.2⟩) := by
  change Y.realization.character
    (lowerMap A hA U ⟨(m : Ambient A), m.property.2⟩) = _
  exact congrFun Y.realization_character _

@[simp] theorem intersectionCharacter_field
    (hY : Representation.IsIrreducible
      (Y.realization.representation.comp
        (Subgroup.inclusion (inf_le_right : innerSubgroup A hA ⊓ U ≤ U)))) :
    (intersectionCharacter A hA U Y hY).field = (lowerRestriction A hA U Y hY).field :=
  OrdinaryIrreducibleCharacter.pullback_field _ _ _

/-- The realization uses the same normal-group identification as the geometry. -/
theorem normal_character_apply
    (hX : Representation.IsIrreducible
      (X.realization.representation.comp (innerSubgroup A hA).subtype))
    (n : normal A) :
    ((inflatedCharacter A hA X hX).pullbackOfEquiv (normalEquiv A).symm).character n =
      X (projection A hA n) := by
  change (inflatedCharacter A hA X hX).character ((normalEquiv A).symm n) = _
  rw [inflatedCharacter_apply]
  exact congrArg X (normalProjection_coe A hA n)

end Feit.CentralInflationCharactersR11
