import Feit.OrdinaryTwistDeterminant

/-! Scalar twists through a genuine group homomorphism leave its kernel
restriction literally unchanged. The existing scalar-twist construction
retains the vector space and irreducibility; the equalities below retain
the actual restricted operators, trace values, constituent multiplicities
and generated character field. No equality of ambient character fields is
claimed, and no irreducibility of the restriction is assumed. -/

noncomputable section
namespace Feit.CharacterTwistRestrictionR3

variable {G H A : Type*} [Group G] [Group H] [Group A]
    (δ : G →* A) (j : H →* G) (hj : ∀ x, δ (j x) = 1)

section Representations
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ℓ : A →* Kˣ) (ρ : Representation K G V)

include hj in
/-- Equality of the actual restricted operators on the same vector space. -/
theorem representation_comp :
    (WreathTensor.scalarTwist (ℓ.comp δ) ρ).comp j = ρ.comp j := by
  apply MonoidHom.ext
  intro x
  apply LinearMap.ext
  intro v
  change (ℓ (δ (j x)) : K) • ρ (j x) v = ρ (j x) v
  rw [hj, map_one, Units.val_one, one_smul]

include hj in
theorem restriction_irreducible_iff :
    Representation.IsIrreducible ((WreathTensor.scalarTwist (ℓ.comp δ) ρ).comp j) ↔
      Representation.IsIrreducible (ρ.comp j) := by
  rw [representation_comp δ j hj ℓ ρ]

end Representations

variable (ℓ : A →* ℂˣ)
include hj

theorem ordinary_character_comp (ρ : OrdinaryIrreducibleCharacter G) :
    (ρ.twist (ℓ.comp δ)).character ∘ j = ρ.character ∘ j := by
  funext x
  change (ρ.twist (ℓ.comp δ)).character (j x) = ρ.character (j x)
  rw [OrdinaryIrreducibleCharacter.twist_character]
  simp only [MonoidHom.comp_apply, hj, map_one, Units.val_one, one_mul]

theorem ordinary_restricted_field (ρ : OrdinaryIrreducibleCharacter G) :
    characterField ((ρ.twist (ℓ.comp δ)).character ∘ j) =
      characterField (ρ.character ∘ j) :=
  congrArg characterField (ordinary_character_comp δ j hj ℓ ρ)

theorem irr_character_comp (χ : Irr G) :
    ((χ.twist (ℓ.comp δ) : G → ℂ) ∘ j) = ((χ : G → ℂ) ∘ j) := by
  funext x
  change χ.twist (ℓ.comp δ) (j x) = χ (j x)
  rw [Irr.twist_apply]
  simp only [MonoidHom.comp_apply, hj, map_one, Units.val_one, one_mul]

theorem irr_restricted_field (χ : Irr G) :
    characterField ((χ.twist (ℓ.comp δ) : G → ℂ) ∘ j) =
      characterField ((χ : G → ℂ) ∘ j) :=
  congrArg characterField (irr_character_comp δ j hj ℓ χ)

theorem irr_pairing [Finite H] (θ : H → ℂ) (χ : Irr G) :
    characterInnerProduct θ ((χ.twist (ℓ.comp δ) : G → ℂ) ∘ j) =
      characterInnerProduct θ ((χ : G → ℂ) ∘ j) :=
  congrArg (characterInnerProduct θ) (irr_character_comp δ j hj ℓ χ)

theorem irr_liesAbove_iff [Finite H] (θ : Irr H) (χ : Irr G) :
    Irr.LiesAbove j θ (χ.twist (ℓ.comp δ)) ↔ Irr.LiesAbove j θ χ := by
  unfold Irr.LiesAbove
  rw [irr_pairing δ j hj ℓ]

/-- The constituents are the same actual irreducible functions, so their
individual fields are unchanged without choosing a new correspondence. -/
theorem constituents_eq [Finite H] (χ : Irr G) :
    {θ : Irr H | Irr.LiesAbove j θ (χ.twist (ℓ.comp δ))} =
      {θ : Irr H | Irr.LiesAbove j θ χ} :=
  Set.ext (fun θ => irr_liesAbove_iff δ j hj ℓ θ χ)

end Feit.CharacterTwistRestrictionR3
