import Feit.InducedConstituentTower

/-!
# Constituent transport from an explicitly identified inducing subgroup

This adapter accepts the literal intersection presentation used by the Mackey
packet: `H : Subgroup L` together with an actual group equivalence `H ≃* K`
whose values agree in the ambient group. It retains the prescribed character
on the actual subgroup `K`, without rewriting dependent subgroup types.
-/

noncomputable section

namespace Feit

variable {G : Type*} [Group G] [Finite G]
  (K L : Subgroup G) (H : Subgroup L) (e : H ≃* K)
  (he : ∀ h : H, ((e h : K) : G) = ((h : L) : G))
  (ν : OrdinaryIrreducibleCharacter K) (τ : OrdinaryIrreducibleCharacter L)

include he

/-- Constituent reciprocity respects a literal ambient-compatible
identification of the inducing subgroup with the prescribed subgroup `K`. -/
theorem nonzeroHom_induced_presentation_iff
    (hτ : τ.character = inducedCharacterFunction H (fun h => ν.character (e h)))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) :
    (∃ f : Representation.IntertwiningMap ν.representation (σ.comp K.subtype), f ≠ 0) ↔
      (∃ f : Representation.IntertwiningMap τ.representation (σ.comp L.subtype), f ≠ 0) := by
  let : Fintype L := Fintype.ofFinite L
  have hs : (σ.comp K.subtype).comp e.toMonoidHom = (σ.comp L.subtype).comp H.subtype := by
    apply MonoidHom.ext
    intro h
    change σ ((e h : K) : G) = σ ((h : L) : G)
    rw [he h]
  have hp := (nonzero_intertwiner_comp_iff_of_surjective ν.representation
    (σ.comp K.subtype) e.toMonoidHom e.surjective).symm
  rw [hs] at hp
  exact hp.trans (nonzeroHom_induced_iff H (ν.pullbackOfEquiv e) τ hτ
    (σ.comp L.subtype))

/-- The occurrence equivalence is stated on actual irreducible trace
functions and is independent of a realization of the ambient character. -/
theorem liesAbove_induced_presentation_iff
    (hτ : τ.character = inducedCharacterFunction H (fun h => ν.character (e h)))
    (χ : Irr G) :
    Irr.LiesAbove K.subtype (Irr.ofOrdinary ν) χ ↔
      Irr.LiesAbove L.subtype (Irr.ofOrdinary τ) χ := by
  rw [Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    K.subtype (Irr.ofOrdinary ν) χ ν.representation χ.realization.representation
      rfl χ.realization_character,
    Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    L.subtype (Irr.ofOrdinary τ) χ τ.representation χ.realization.representation
      rfl χ.realization_character]
  exact nonzeroHom_induced_presentation_iff K L H e he ν τ hτ χ.realization.representation

/-- The actual BKNT occurrence premise follows from the positive homogeneous
restriction and the literal induction formula in the Mackey presentation. -/
theorem liesAbove_of_induced_presentation_homogeneous_restriction
    (hτ : τ.character = inducedCharacterFunction H (fun h => ν.character (e h)))
    (χ : Irr G) (m : ℕ) (hm : 0 < m)
    (hχ : ∀ l : L, χ (l : G) = (m : ℂ) * τ.character l) :
    Irr.LiesAbove K.subtype (Irr.ofOrdinary ν) χ := by
  apply (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    K.subtype (Irr.ofOrdinary ν) χ ν.representation χ.realization.representation
      rfl χ.realization_character).mpr
  apply (nonzeroHom_induced_presentation_iff K L H e he ν τ hτ
    χ.realization.representation).mpr
  let : Representation.IsIrreducible τ.representation := τ.irreducible
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
  have hchar : Representation.character (χ.realization.representation.comp L.subtype) =
      fun l => (m : ℂ) * τ.character l := by
    funext l
    change χ.realization.character (l : G) = _
    rw [χ.realization_character]
    exact hχ l
  rw [finrank_intertwining_of_character_multiple τ.representation
    (χ.realization.representation.comp L.subtype) m hchar]
  exact hm

end Feit
