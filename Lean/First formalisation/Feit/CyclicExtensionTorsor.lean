import Feit.CyclicExtensionDifference
import Mathlib.Algebra.Torsor.Defs

/-!
# Actual character extensions form a quotient-line torsor

Freeness and transitivity hold for every finite quotient. Cyclicity is needed
only for the separate existence theorem. The carrier is the already-defined
subtype of actual irreducible trace functions, not chosen matrix realizations.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal] (θ : Irr N)

theorem realization_restriction_character (X : CharacterExtensions N θ) :
    Representation.character (X.val.realization.representation.comp N.subtype) =
      θ.realization.character := by
  funext n
  change X.val.realization.character (n : A) = θ.realization.character n
  rw [Irr.realization_character, Irr.realization_character]
  exact X.property n

/-- Every realization of an extension has the prescribed irreducible restriction. -/
theorem realization_restriction_irreducible (X : CharacterExtensions N θ) :
    Representation.IsIrreducible (X.val.realization.representation.comp N.subtype) := by
  letI : Representation.IsIrreducible θ.realization.representation := θ.realization.irreducible
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    θ.realization.representation (X.val.realization.representation.comp N.subtype)
    (realization_restriction_character N θ X).symm
  let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  have hf : Function.Bijective f := e.toLinearEquiv.bijective
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact IsSimpleModule.congr (LinearEquiv.ofBijective f hf).symm

/-- Unique quotient twisting of actual ordinary extension characters. -/
theorem existsUnique_twist (X Y : CharacterExtensions N θ) :
    ∃! ℓ : A ⧸ N →* ℂˣ, ℓ • X = Y := by
  let R := X.val.realization.representation
  let S := Y.val.realization.representation
  letI : Nonempty (Fin X.val.realization.dimension) :=
    ⟨⟨0, X.val.realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (R.comp N.subtype) :=
    realization_restriction_irreducible N θ X
  have hchar : Representation.character (R.comp N.subtype) =
      Representation.character (S.comp N.subtype) :=
    (realization_restriction_character N θ X).trans
      (realization_restriction_character N θ Y).symm
  refine ⟨CyclicExtensionDifference.line N R S, ?_, ?_⟩
  · apply ext N θ
    intro g
    rw [smul_apply]
    have he := CyclicExtensionDifference.character_eq_line_mul N R S hchar g
    change Y.val.realization.character g =
      (CyclicExtensionDifference.line N R S (QuotientGroup.mk' N g) : ℂ) *
        X.val.realization.character g at he
    rw [Irr.realization_character, Irr.realization_character] at he
    exact he.symm
  · intro ℓ hℓ
    apply CyclicExtensionDifference.line_unique N R S hchar ℓ
    intro g
    have he := congrArg (fun Z : CharacterExtensions N θ => Z g) hℓ
    rw [smul_apply] at he
    change Y.val.realization.character g =
      (ℓ (QuotientGroup.mk' N g) : ℂ) * X.val.realization.character g
    rw [Irr.realization_character, Irr.realization_character]
    exact he.symm

/-- The unique actual quotient line transporting Y to X. -/
def difference (X Y : CharacterExtensions N θ) : A ⧸ N →* ℂˣ :=
  Classical.choose (existsUnique_twist N θ Y X)

theorem difference_smul (X Y : CharacterExtensions N θ) :
    difference N θ X Y • Y = X :=
  (Classical.choose_spec (existsUnique_twist N θ Y X)).1

theorem smul_difference (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) :
    difference N θ (ℓ • X) X = ℓ :=
  ((Classical.choose_spec (existsUnique_twist N θ X (ℓ • X))).2 ℓ rfl).symm

/-- No cyclicity is needed for the torsor after actual existence is known. -/
instance [Nonempty (CharacterExtensions N θ)] :
    Torsor (A ⧸ N →* ℂˣ) (CharacterExtensions N θ) where
  toMulAction := inferInstance
  sdiv := difference N θ
  sdiv_smul' := difference_smul N θ
  smul_sdiv' := smul_difference N θ

end Feit.CharacterExtensions
