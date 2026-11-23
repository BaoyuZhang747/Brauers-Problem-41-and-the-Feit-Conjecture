import Feit.VirtualMultiplicityGalois
import Feit.VirtualMultiplicityTwistCharacter
import Feit.OrdinaryRealization

/-!
# Deriving the inverse virtual multiplicity return

An actual scalar return of the chosen extension and fixedness of the input
virtual character imply the inverse return of its constructed quotient
multiplicity. The conjugate normal irreducibility required by Galois
naturality is derived from the actual extension equivalence.
-/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {G : Type*} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (h : BrauerRealisationInput G)
  (ρ : OrdinaryIrreducibleCharacter G)
  [Representation.IsIrreducible (ρ.representation.comp N.subtype)]

theorem coefficientConjugate_eq_galois (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (ρ.coefficientConjugate h σ).character =
      (Irr.galoisConjugate h σ (Irr.ofOrdinary ρ) : G → ℂ) := by
  funext g
  rw [OrdinaryIrreducibleCharacter.coefficientConjugate_character,
    Irr.galoisConjugate_apply]
  congr 2
  apply Subtype.ext
  rw [Irr.closureValue_coe]
  exact (h.realise ρ).affords g

/-- The inverse return is a consequence of actual Hom actions and fixed input values. -/
theorem characterMap_inverse_return (hQ : BrauerRealisationInput (G ⧸ N))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : G ⧸ N →* ℂˣ)
    (hρ : Irr.galoisConjugate h σ (Irr.ofOrdinary ρ) =
      (Irr.ofOrdinary ρ).twist (ℓ.comp (QuotientGroup.mk' N)))
    (β : VirtualCharacter G) (hβ : VirtualCharacter.galois h σ β = β) :
    VirtualCharacter.galois hQ σ (characterMap N ρ.representation β) =
      VirtualCharacter.twist (characterMap N ρ.representation β) ℓ⁻¹ := by
  let ψ := ρ.twist (ℓ.comp (QuotientGroup.mk' N))
  have heq : (ρ.coefficientConjugate h σ).character = ψ.character := by
    rw [coefficientConjugate_eq_galois h ρ σ, hρ]
    funext g
    simp [ψ]
  let e : Representation.Equiv (ρ.coefficientConjugate h σ).representation
      (twistExtension N ρ.representation ℓ) :=
    OrdinaryIrreducibleCharacter.representationEquivOfCharacterEq heq
  let eN : Representation.Equiv
      ((ρ.coefficientConjugate h σ).representation.comp N.subtype)
      ((twistExtension N ρ.representation ℓ).comp N.subtype) :=
    .mk e.toLinearEquiv (fun n => e.toIntertwiningMap.isIntertwining' n)
  let : Representation.IsIrreducible ((twistExtension N ρ.representation ℓ).comp N.subtype) :=
    twistExtension_normal_irreducible N ρ.representation ℓ
  let : Representation.IsIrreducible ((ρ.coefficientConjugate h σ).representation.comp N.subtype) :=
    isIrreducible_of_representationEquiv eN
  rw [characterMap_galois N h ρ hQ σ, hβ,
    characterMap_congr N e, characterMap_twistExtension]

end Feit.VirtualMultiplicity
