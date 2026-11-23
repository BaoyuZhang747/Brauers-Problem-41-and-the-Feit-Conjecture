import Feit.ConductorWidthCoindTrans

/-! An irreducible character induced from J is induced from an actual
irreducible of every intermediate subgroup L. All stages use coinduction on
literal equivariant-function spaces and its proved finite character formula. -/

noncomputable section
namespace Feit.ConductorWidth

set_option backward.isDefEq.respectTransparency false in
theorem exists_irreducible_intermediate
    {G : Type*} [Group G] [Finite G] (J L : Subgroup G) (hJL : J ≤ L)
    (χ : OrdinaryIrreducibleCharacter G) (ξ : OrdinaryIrreducibleCharacter J)
    (hind : χ.character = inducedCharacterFunction J ξ.character) :
    ∃ η : OrdinaryIrreducibleCharacter L,
      χ.character = inducedCharacterFunction L η.character := by
  classical
  letI := Fintype.ofFinite G
  letI := χ.irreducible
  let R : Representation ℂ L (Representation.coindV (Subgroup.inclusion hJL) ξ.representation) :=
    Representation.coind (Subgroup.inclusion hJL) ξ.representation
  have hχ : χ.representation.character =
      (Representation.coind J.subtype ξ.representation).character :=
    hind.trans (coind_character_eq_inducedCharacterFunction J ξ.representation).symm
  let S : Representation ℂ G (Representation.coindV L.subtype R) :=
    Representation.coind L.subtype R
  let e : Representation.Equiv S
      (Representation.coind J.subtype ξ.representation) :=
    coindTransEquiv (Subgroup.inclusion hJL) L.subtype ξ.representation
  have hL : χ.character = inducedCharacterFunction L R.character :=
    hχ.trans ((Representation.char_iso e).symm.trans
      (coind_character_eq_inducedCharacterFunction L R))
  obtain ⟨η, _, hη⟩ := exists_irreducible_inducer L R χ hL
  exact ⟨η, hη⟩

end Feit.ConductorWidth
