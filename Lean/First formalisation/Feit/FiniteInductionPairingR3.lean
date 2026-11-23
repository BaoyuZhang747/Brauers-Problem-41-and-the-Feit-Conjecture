import Feit.InductionConstituents
import Feit.VirtualFiberProductTransport

/-! Exact character-pairing reciprocity for the actual finite induction model.
The proof reuses the existing linear equivalence of intertwining spaces and
the proved coinduction trace. The ambient representation may be reducible;
no occurrence, multiplicity, or naming convention for its character is assumed. -/

noncomputable section
namespace Feit.FiniteInductionPairingR3

variable {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem induced_representation (H : Subgroup G)
    (η : Representation ℂ H V) (ρ : Representation ℂ G W) :
    characterInnerProduct (inducedCharacterFunction H η.character) ρ.character =
      characterInnerProduct η.character (fun h => ρ.character (h : G)) := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype H := Fintype.ofFinite H
  symm
  calc
    _ = characterInnerProduct (Representation.character (ρ.comp H.subtype)) η.character :=
      characterInnerProduct_comm _ _
    _ = (Module.finrank ℂ (Representation.IntertwiningMap
        (ρ.comp H.subtype) η) : ℂ) := characterInnerProduct_eq_finrank _ _
    _ = (Module.finrank ℂ (Representation.IntertwiningMap
        ρ (Representation.coind H.subtype η)) : ℂ) :=
      congrArg (fun n : ℕ => (n : ℂ)) (coindFrobeniusEquiv H η ρ).finrank_eq
    _ = characterInnerProduct ρ.character
        (Representation.coind H.subtype η).character :=
      (characterInnerProduct_eq_finrank _ _).symm
    _ = characterInnerProduct ρ.character (inducedCharacterFunction H η.character) := by
      rw [coind_character_eq_inducedCharacterFunction]
    _ = _ := characterInnerProduct_comm _ _

theorem induced_irr (H : Subgroup G) (η : Irr H) (ρ : Representation ℂ G W) :
    characterInnerProduct (inducedCharacterFunction H η) ρ.character =
      characterInnerProduct η (fun h => ρ.character (h : G)) := by
  have h := induced_representation H η.realization.representation ρ
  change characterInnerProduct (inducedCharacterFunction H η.realization.character) ρ.character =
    characterInnerProduct η.realization.character (fun h => ρ.character (h : G)) at h
  simpa only [Irr.realization_character] using h

theorem induced_irr_irr (H : Subgroup G) (η : Irr H) (ρ : Irr G) :
    characterInnerProduct (inducedCharacterFunction H η) ρ =
      characterInnerProduct η (fun h => ρ (h : G)) := by
  have h := induced_irr H η ρ.realization.representation
  change characterInnerProduct (inducedCharacterFunction H η) ρ.realization.character =
    characterInnerProduct η (fun h => ρ.realization.character (h : G)) at h
  simpa only [Irr.realization_character] using h

end Feit.FiniteInductionPairingR3
