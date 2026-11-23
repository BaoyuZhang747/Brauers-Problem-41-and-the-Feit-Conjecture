import Feit.VirtualMultiplicityTargetTwistR11
import Feit.VirtualMultiplicityReturn

/-! Actual integral quotient multiplicity under a prescribed twist of the input.
This derives the signed virtual return needed by exc:coprime-virtual. -/
noncomputable section
namespace Feit.VirtualMultiplicityTwistedInputR11
open VirtualMultiplicity
variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup G) [N.Normal] (R : Representation ℂ G V)
  [Representation.IsIrreducible (R.comp N.subtype)]

/-- Chosen irreducible realizations do not change the actual target twist. -/
theorem irreducible_target_character (χ : Irr G) (ℓ : G ⧸ N →* ℂˣ)
    (q : G ⧸ N) :
    (representation N R (χ.twist (ℓ.comp (QuotientGroup.mk' N))).realization.representation).character q =
      (ℓ q : ℂ) * (representation N R χ.realization.representation).character q := by
  let ψ := χ.realization.twist (ℓ.comp (QuotientGroup.mk' N))
  have heq : (χ.twist (ℓ.comp (QuotientGroup.mk' N))).realization.character = ψ.character := by
    funext g
    rw [Irr.realization_character]
    rfl
  let e : Representation.Equiv
      (χ.twist (ℓ.comp (QuotientGroup.mk' N))).realization.representation
      (twistExtension N χ.realization.representation ℓ) :=
    OrdinaryIrreducibleCharacter.representationEquivOfCharacterEq heq
  rw [congrFun (character_congr N (Representation.Equiv.refl R) e) q]
  exact VirtualMultiplicityTargetTwistR11.character_targetTwist N R χ.realization.representation ℓ q

/-- Quotient Hom multiplicity carries the input line with the same orientation. -/
theorem characterMap_twist_input (β : VirtualCharacter G) (ℓ : G ⧸ N →* ℂˣ) :
    characterMap N R (VirtualCharacter.twist β (ℓ.comp (QuotientGroup.mk' N))) =
      VirtualCharacter.twist (characterMap N R β) ℓ := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β γ hβ hγ => simp only [VirtualCharacter.twist_add, map_add, hβ, hγ]
  | single χ n =>
    apply VirtualCharacter.character_injective
    funext q
    rw [VirtualCharacter.twist_single, characterMap_single,
      VirtualCharacter.character_zsmul, VirtualCharacter.character_twist,
      characterMap_single, VirtualCharacter.character_zsmul]
    simp only [Pi.smul_apply, zsmul_eq_mul]
    change (n : ℂ) * VirtualCharacter.character
        (irreducibleTerm N R (χ.twist (ℓ.comp (QuotientGroup.mk' N)))) q =
      (ℓ q : ℂ) * ((n : ℂ) * VirtualCharacter.character (irreducibleTerm N R χ) q)
    rw [irreducibleTerm_character, irreducibleTerm_character,
      irreducible_target_character N R χ ℓ q]
    ring

variable (hG : BrauerRealisationInput G) (ρ : OrdinaryIrreducibleCharacter G)
  [Representation.IsIrreducible (ρ.representation.comp N.subtype)]

/-- Both the chosen extension and the actual input may have prescribed returns.
The quotient virtual return is derived from actual Hom naturality. -/
theorem characterMap_return (hQ : BrauerRealisationInput (G ⧸ N))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u t : G ⧸ N →* ℂˣ)
    (hρ : Irr.galoisConjugate hG σ (Irr.ofOrdinary ρ) =
      (Irr.ofOrdinary ρ).twist (u.comp (QuotientGroup.mk' N)))
    (β : VirtualCharacter G)
    (hβ : VirtualCharacter.galois hG σ β =
      VirtualCharacter.twist β (t.comp (QuotientGroup.mk' N))) :
    VirtualCharacter.galois hQ σ (characterMap N ρ.representation β) =
      VirtualCharacter.twist (characterMap N ρ.representation β) (u⁻¹ * t) := by
  let ψ := ρ.twist (u.comp (QuotientGroup.mk' N))
  have heq : (ρ.coefficientConjugate hG σ).character = ψ.character := by
    rw [coefficientConjugate_eq_galois hG ρ σ, hρ]
    funext g
    simp [ψ]
  let e : Representation.Equiv (ρ.coefficientConjugate hG σ).representation
      (twistExtension N ρ.representation u) :=
    OrdinaryIrreducibleCharacter.representationEquivOfCharacterEq heq
  let eN : Representation.Equiv
      ((ρ.coefficientConjugate hG σ).representation.comp N.subtype)
      ((twistExtension N ρ.representation u).comp N.subtype) :=
    .mk e.toLinearEquiv (fun n => e.toIntertwiningMap.isIntertwining' n)
  let : Representation.IsIrreducible ((twistExtension N ρ.representation u).comp N.subtype) :=
    twistExtension_normal_irreducible N ρ.representation u
  let : Representation.IsIrreducible ((ρ.coefficientConjugate hG σ).representation.comp N.subtype) :=
    isIrreducible_of_representationEquiv eN
  rw [characterMap_galois N hG ρ hQ σ, hβ,
    characterMap_congr N e, characterMap_twist_input,
    characterMap_twistExtension]
  apply VirtualCharacter.character_injective
  funext q
  simp only [VirtualCharacter.character_twist, MonoidHom.mul_apply, Units.val_mul]
  ring

end Feit.VirtualMultiplicityTwistedInputR11
