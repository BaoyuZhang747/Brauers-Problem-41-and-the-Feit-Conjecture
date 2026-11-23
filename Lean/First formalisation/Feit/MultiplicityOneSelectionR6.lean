import Feit.IsotypicStabilizerTraceR2
import Feit.CyclicIrreducibleExtension
import Feit.OrdinaryCoordinates

/-!
# Actual extension selected by an invariant multiplicity-one constituent

This constructs the character on the literal isotypic space of an ambient
representation. The irreducible normal character, its invariance, and its
actual multiplicity one are the only mathematical premises. This is the
selection step in round08 `hc:multiplicity-one`, not yet its induction or
coefficient-twist assembly.
-/

noncomputable section
namespace Feit.MultiplicityOneSelectionR6
open scoped Classical BigOperators
open IsotypicStabilizerTraceR2

variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup A) [N.Normal] (χ : Irr N)
  (hinv : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)

local instance : Fintype N := Fintype.ofFinite N

/-- Invariance makes the actual character stabilizer contain the whole group. -/
def ambientLift : A →* stabilizer N χ where
  toFun a := ⟨⟨a, by rw [Subgroup.normalizer_eq_top]; trivial⟩, by
    apply (Irr.automorphism_eq_self_iff _ χ).mpr
    intro n
    exact hinv a n⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem inclusion_ambientLift (a : A) :
    inclusion N χ (ambientLift N χ hinv a) = a := rfl

@[simp] theorem ambientLift_subgroup (n : N) :
    ambientLift N χ hinv (n : A) = subgroupInclusion N χ n := rfl

/-- The action of all of `A` on the actual chi-isotypic subspace. -/
def selectedRepresentation (ρ : Representation ℂ A V) :
    Representation ℂ A (space ρ N χ) :=
  (representation ρ N χ).comp (ambientLift N χ hinv)

theorem selected_restriction (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1)
    (n : N) : (selectedRepresentation N χ hinv ρ).character (n : A) = χ n :=
  restriction_character ρ N χ hmult n

theorem selected_irreducible (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1) :
    Representation.IsIrreducible (selectedRepresentation N χ hinv ρ) := by
  let R := selectedRepresentation N χ hinv ρ
  let : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  let : Representation.IsIrreducible (R.comp N.subtype) :=
    MatchedTensorNormal.isIrreducible_of_character_eq χ.realization.representation
      (R.comp N.subtype) (by
        funext n
        exact (congrFun χ.realization_character n).trans
          (selected_restriction N χ hinv ρ hmult n).symm)
  let : Nontrivial (space ρ N χ) := Module.finrank_pos_iff.mp (by
    rw [finrank_space ρ N χ hmult]
    exact χ.degree_pos)
  exact CyclicIrreducibleExtension.irreducible_of_restriction N R

/-- The chosen extension is an actual irreducible character of the ambient group. -/
def selected (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1) :
    OrdinaryIrreducibleCharacter A :=
  OrdinaryIrreducibleCharacter.ofRepresentation (selectedRepresentation N χ hinv ρ)
    (selected_irreducible N χ hinv ρ hmult)

theorem selected_character (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1) :
    (selected N χ hinv ρ hmult).character =
      (selectedRepresentation N χ hinv ρ).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

theorem selected_extends (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1)
    (n : N) : (selected N χ hinv ρ hmult).character (n : A) = χ n := by
  rw [selected_character]
  exact selected_restriction N χ hinv ρ hmult n

/-- The formula keeps the unchanged ambient trace and actual normal character. -/
theorem selected_formula (ρ : Representation ℂ A V)
    (hmult : characterInnerProduct (χ : N → ℂ) (ρ.character ∘ N.subtype) = 1)
    (a : A) : (selected N χ hinv ρ hmult).character a =
      χ 1 / (Nat.card N : ℂ) * ∑ n : N, χ n⁻¹ * ρ.character (a * n) := by
  rw [selected_character]
  exact character_formula ρ N χ (ambientLift N χ hinv a)

end Feit.MultiplicityOneSelectionR6
