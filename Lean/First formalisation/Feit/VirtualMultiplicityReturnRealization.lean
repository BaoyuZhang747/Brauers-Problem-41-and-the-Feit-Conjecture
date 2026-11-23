import Feit.VirtualMultiplicityReturn

/-! The inverse return on an arbitrary actual finite-dimensional complex realization. -/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup G) [N.Normal] (h : BrauerRealisationInput G)
  (R : Representation ℂ G V)
  [Representation.IsIrreducible (R.comp N.subtype)]

/-- Transport the proved return to any actual realization of the chosen extension. -/
theorem characterMap_inverse_return_of_equiv (ρ : OrdinaryIrreducibleCharacter G)
    (e : Representation.Equiv R ρ.representation)
    (hQ : BrauerRealisationInput (G ⧸ N))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : G ⧸ N →* ℂˣ)
    (hρ : Irr.galoisConjugate h σ (Irr.ofOrdinary ρ) =
      (Irr.ofOrdinary ρ).twist (ℓ.comp (QuotientGroup.mk' N)))
    (β : VirtualCharacter G) (hβ : VirtualCharacter.galois h σ β = β) :
    VirtualCharacter.galois hQ σ (characterMap N R β) =
      VirtualCharacter.twist (characterMap N R β) ℓ⁻¹ := by
  let eN : Representation.Equiv (R.comp N.subtype) (ρ.representation.comp N.subtype) :=
    .mk e.toLinearEquiv (fun n => e.toIntertwiningMap.isIntertwining' n)
  let : Representation.IsIrreducible (ρ.representation.comp N.subtype) :=
    isIrreducible_of_representationEquiv eN.symm
  rw [characterMap_congr N e]
  exact characterMap_inverse_return N h ρ hQ σ ℓ hρ β hβ

/-- The coordinate realization of an actual extension is sufficient; no
additional equivalence or coefficient-realization premise is requested. -/
theorem characterMap_inverse_return_realization
    [Representation.IsIrreducible R]
    (hQ : BrauerRealisationInput (G ⧸ N))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : G ⧸ N →* ℂˣ)
    (hR : Irr.galoisConjugate h σ (Irr.ofOrdinary (ordinaryRealization R)) =
      (Irr.ofOrdinary (ordinaryRealization R)).twist (ℓ.comp (QuotientGroup.mk' N)))
    (β : VirtualCharacter G) (hβ : VirtualCharacter.galois h σ β = β) :
    VirtualCharacter.galois hQ σ (characterMap N R β) =
      VirtualCharacter.twist (characterMap N R β) ℓ⁻¹ :=
  characterMap_inverse_return_of_equiv N h R (ordinaryRealization R)
    (coordinateRepresentationEquiv R) hQ σ ℓ hR β hβ

end Feit.VirtualMultiplicity
