import Feit.Ordinary
import Feit.Conductor

/-!
# Transport of ordinary characters along surjective homomorphisms

A surjective change of the acting group preserves precisely the invariant
subspaces. This proves irreducibility of the pulled-back representation and
preserves its degree, character value field, and conductor.
-/

noncomputable section

namespace Feit

section Subrepresentations

variable {G H k V : Type*} [Monoid G] [Monoid H] [Field k]
  [AddCommGroup V] [Module k V]

/-- A surjective acting-group homomorphism does not change the lattice of
invariant subspaces of a representation. -/
def subrepresentationCompOrderIso (ρ : Representation k G V) (f : H →* G)
    (hf : Function.Surjective f) :
    Subrepresentation ρ ≃o Subrepresentation (ρ.comp f) where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule h := S.apply_mem_toSubmodule (f h) }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g := by
        obtain ⟨h, rfl⟩ := hf g
        exact S.apply_mem_toSubmodule h }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Irreducibility is preserved and reflected by pullback along a surjective
homomorphism of acting monoids. -/
theorem isIrreducible_comp_iff_of_surjective (ρ : Representation k G V)
    (f : H →* G) (hf : Function.Surjective f) :
    Representation.IsIrreducible (ρ.comp f) ↔ Representation.IsIrreducible ρ :=
  (subrepresentationCompOrderIso ρ f hf).isSimpleOrder_iff.symm

end Subrepresentations

namespace OrdinaryIrreducibleCharacter

variable {G H : Type*} [Group G] [Group H]

/-- The actual irreducible representation obtained by composing the acting
group with a surjective homomorphism. -/
def pullback (χ : OrdinaryIrreducibleCharacter G) (f : H →* G)
    (hf : Function.Surjective f) : OrdinaryIrreducibleCharacter H where
  dimension := χ.dimension
  representation := χ.representation.comp f
  irreducible := (isIrreducible_comp_iff_of_surjective χ.representation f hf).mpr χ.irreducible

@[simp]
theorem pullback_degree (χ : OrdinaryIrreducibleCharacter G) (f : H →* G)
    (hf : Function.Surjective f) : (χ.pullback f hf).degree = χ.degree := rfl

@[simp]
theorem pullback_representation (χ : OrdinaryIrreducibleCharacter G) (f : H →* G)
    (hf : Function.Surjective f) :
    (χ.pullback f hf).representation = χ.representation.comp f := rfl

@[simp]
theorem pullback_character (χ : OrdinaryIrreducibleCharacter G) (f : H →* G)
    (hf : Function.Surjective f) (h : H) :
    (χ.pullback f hf).character h = χ.character (f h) := rfl

@[simp]
theorem pullback_field (χ : OrdinaryIrreducibleCharacter G) (f : H →* G)
    (hf : Function.Surjective f) : (χ.pullback f hf).field = χ.field :=
  characterField_comp_eq_of_surjective χ.character f hf

@[simp]
theorem pullback_conductor (χ : OrdinaryIrreducibleCharacter G) (f : H →* G)
    (hf : Function.Surjective f) :
    characterConductor (χ.pullback f hf).character = characterConductor χ.character :=
  congrArg conductor (χ.pullback_field f hf)

/-- Transport across a group isomorphism, retaining an actual irreducible
complex representation on the same coordinate space. -/
def pullbackOfEquiv (χ : OrdinaryIrreducibleCharacter G) (e : H ≃* G) :
    OrdinaryIrreducibleCharacter H :=
  χ.pullback e.toMonoidHom e.surjective

end OrdinaryIrreducibleCharacter
end Feit
