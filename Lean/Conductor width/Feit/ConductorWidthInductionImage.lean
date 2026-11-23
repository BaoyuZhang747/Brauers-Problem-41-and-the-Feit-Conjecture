import Feit.ConductorWidthPrimitiveTransport

/-! # Transport an actual inducing presentation to the image subgroup -/

noncomputable section
namespace Feit.ConductorWidth

variable {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]

theorem transport_induced_presentation (e : A ≃* B) (J : Subgroup A)
    (ξ : OrdinaryIrreducibleCharacter J) (χ : OrdinaryIrreducibleCharacter A)
    (hind : χ.character = inducedCharacterFunction J ξ.character) :
    ∃ η : OrdinaryIrreducibleCharacter (J.map e.toMonoidHom),
      (χ.pullbackOfEquiv e.symm).character =
        inducedCharacterFunction (J.map e.toMonoidHom) η.character := by
  let L : Subgroup B := J.map e.toMonoidHom
  have hmem : ∀ b : B, e.symm b ∈ J ↔ b ∈ L := by
    intro b
    constructor
    · intro hb
      exact ⟨e.symm b, hb, e.apply_symm_apply b⟩
    · rintro ⟨a, ha, rfl⟩
      change e.symm (e a) ∈ J
      rw [e.symm_apply_apply]
      exact ha
  let E : L ≃* J := InductionTransport.subgroupEquiv e.symm L J hmem
  refine ⟨ξ.pullbackOfEquiv E, ?_⟩
  funext b
  change χ.character (e.symm b) = inducedCharacterFunction L (fun l => ξ.character (E l)) b
  rw [hind]
  exact (InductionTransport.induced e.symm L J hmem ξ.character b).symm

end Feit.ConductorWidth
