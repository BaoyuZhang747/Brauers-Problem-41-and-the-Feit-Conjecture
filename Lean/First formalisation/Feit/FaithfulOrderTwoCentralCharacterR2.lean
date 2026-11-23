import Feit.CentralCharacter
import Feit.LinearCharacters
import Feit.CharacterTypes
import Feit.TwoElementLinearCharacters

/-! The actual nontrivial linear central character below a faithful ordinary
irreducible character when the center has order two. The character and its
nonzero constituent map are constructed from the original representation.
This is an elementary input to relative-defect arguments, not a block theorem. -/

noncomputable section
namespace Feit.FaithfulOrderTwoCentralCharacterR2

variable {G : Type*} [Group G]
  (ρ : OrdinaryIrreducibleCharacter G)

abbrev line : Subgroup.center G →* ℂˣ := ρ.centralCharacter

def ordinary : OrdinaryIrreducibleCharacter (Subgroup.center G) :=
  .ofLinearCharacter (line ρ)

def character : Irr (Subgroup.center G) := Irr.ofOrdinary (ordinary ρ)

@[simp] theorem ordinary_degree : (ordinary ρ).degree = 1 := rfl

@[simp] theorem character_degree : (character ρ).degree = 1 := by
  rw [character, Irr.degree_ofOrdinary, ordinary_degree]

@[simp] theorem ordinary_apply (z : Subgroup.center G) :
    (ordinary ρ).character z = (line ρ z : ℂ) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ z

@[simp] theorem character_apply (z : Subgroup.center G) :
    character ρ z = (line ρ z : ℂ) := ordinary_apply ρ z

/-- The original upper operators, rather than only their traces, afford
the constructed central line. -/
theorem representation_center (z : Subgroup.center G) :
    ρ.representation z.val = character ρ z •
      (1 : Module.End ℂ (Fin ρ.dimension → ℂ)) := by
  rw [character_apply]
  exact ρ.representation_center z

theorem restriction_character (z : Subgroup.center G) :
    ρ.character z.val = (ρ.degree : ℂ) * character ρ z := by
  rw [character_apply]
  exact ρ.character_center z

section Finite
variable [Finite G]

/-- The full restriction has the constructed central line with multiplicity
equal to the degree of the original irreducible representation. -/
theorem restriction_pairing :
    characterInnerProduct (character ρ : Subgroup.center G → ℂ)
      (ρ.character ∘ (Subgroup.center G).subtype) = (ρ.degree : ℂ) := by
  classical
  have hself : characterInnerProduct (ordinary ρ).character (ordinary ρ).character = 1 := by
    let : Representation.IsIrreducible (ordinary ρ).representation := (ordinary ρ).irreducible
    change characterInnerProduct (ordinary ρ).representation.character
      (ordinary ρ).representation.character = 1
    rw [characterInnerProduct_eq_finrank,
      Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  have he : ρ.character ∘ (Subgroup.center G).subtype =
      fun z => (ρ.degree : ℂ) * (ordinary ρ).character z := by
    funext z
    exact restriction_character ρ z
  rw [he]
  change characterInnerProduct (ordinary ρ).character
    (fun z => (ρ.degree : ℂ) * (ordinary ρ).character z) = _
  have hscale : characterInnerProduct (ordinary ρ).character
      (fun z => (ρ.degree : ℂ) * (ordinary ρ).character z) =
      (ρ.degree : ℂ) * characterInnerProduct (ordinary ρ).character (ordinary ρ).character := by
    unfold characterInnerProduct
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hscale, hself, mul_one]

theorem liesAbove : Irr.LiesAbove (Subgroup.center G).subtype (character ρ) (Irr.ofOrdinary ρ) := by
  change characterInnerProduct (character ρ : Subgroup.center G → ℂ)
    (ρ.character ∘ (Subgroup.center G).subtype) ≠ 0
  rw [restriction_pairing]
  exact Nat.cast_ne_zero.mpr ρ.degree_pos.ne'

/-- A genuine nonzero intertwiner into the restriction of the same original
representation is derived from the calculated positive multiplicity. -/
theorem exists_constituent_map :
    ∃ f : Representation.IntertwiningMap (ordinary ρ).representation
      (ρ.representation.comp (Subgroup.center G).subtype), f ≠ 0 := by
  apply (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    (Subgroup.center G).subtype (character ρ) (Irr.ofOrdinary ρ)
    (ordinary ρ).representation ρ.representation rfl rfl).mp
  exact liesAbove ρ

end Finite

theorem line_injective (hfaithful : Function.Injective ρ.representation) :
    Function.Injective (line ρ) :=
  ρ.centralCharacter_injective_iff.mpr (hfaithful.comp Subtype.val_injective)

theorem line_value_sq (hZ : Nat.card (Subgroup.center G) = 2)
    (z : Subgroup.center G) : line ρ z ^ 2 = 1 := by
  have hz : z ^ 2 = 1 := by simpa only [hZ] using (pow_card_eq_one' (x := z))
  rw [← map_pow, hz, map_one]

/-- The faithful central line sends the unique nonidentity central element
to minus one, with no independently chosen nontrivial line. -/
theorem line_value_of_ne_one (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2) (z : Subgroup.center G) (hz : z ≠ 1) :
    line ρ z = -1 := by
  rcases Units.eq_or_eq_neg_of_sq_eq_sq (line ρ z) 1
    (by simpa using line_value_sq ρ hZ z) with h | h
  · exact (hz (line_injective ρ hfaithful (h.trans (map_one (line ρ)).symm))).elim
  · exact h

theorem character_value_of_ne_one (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2) (z : Subgroup.center G) (hz : z ≠ 1) :
    character ρ z = -1 := by
  rw [character_apply, line_value_of_ne_one ρ hfaithful hZ z hz]
  rfl

theorem line_ne_one (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2) : line ρ ≠ 1 := by
  obtain ⟨z, hz, _⟩ := (Nat.card_eq_two_iff' (1 : Subgroup.center G)).mp hZ
  intro h
  apply hz
  apply line_injective ρ hfaithful
  rw [h]
  rfl

theorem character_nontrivial (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2) :
    (character ρ : Subgroup.center G → ℂ) ≠ fun _ => 1 := by
  intro h
  apply line_ne_one ρ hfaithful hZ
  ext z
  simpa only [character_apply, MonoidHom.one_apply, Units.val_one] using congrFun h z

/-- On a group of order two this is the uniquely determined nontrivial
linear character, so the source's unspecified choice is identified. -/
theorem eq_of_nontrivial_line [Finite G] (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2)
    (ν : Subgroup.center G →* ℂˣ) (hν : ν ≠ 1) : line ρ = ν :=
  TwoElementLinearCharacters.eq_of_trivial_iff hZ (line ρ) ν
    ⟨fun h => (line_ne_one ρ hfaithful hZ h).elim, fun h => (hν h).elim⟩

/-- Rationality follows from the order-two center itself; no rationality
assumption on the original upper character is required here. -/
theorem rational_values (hZ : Nat.card (Subgroup.center G) = 2)
    (z : Subgroup.center G) : ∃ q : ℚ, character ρ z = q := by
  rcases Units.eq_or_eq_neg_of_sq_eq_sq (line ρ z) 1
    (by simpa using line_value_sq ρ hZ z) with h | h
  · refine ⟨1, ?_⟩
    rw [character_apply, h]
    norm_num
  · refine ⟨-1, ?_⟩
    rw [character_apply, h]
    norm_num

theorem field_eq_bot (hZ : Nat.card (Subgroup.center G) = 2) :
    (character ρ).field = ⊥ := by
  apply le_antisymm _ bot_le
  apply characterField_le_iff.mpr
  intro z
  obtain ⟨q, hq⟩ := rational_values ρ hZ z
  rw [hq]
  exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem q

end Feit.FaithfulOrderTwoCentralCharacterR2
