import Feit.SignedCharacterCoordinatesR6
import Feit.InducedRepresentation

/-! Signed-coordinate reconstruction applies to the literal finite induced
character, including actual inflation along a Levi projection. Its
representation is constructed by coinduction and the trace formula is the
already proved finite character identity. No supplied expansion is needed. -/

noncomputable section
namespace Feit.SignedInducedCharacterCoordinatesR6
open SignedCharacterCoordinatesR6

variable {G I V : Type} [Group G] [Finite G] [Fintype I]
  [AddCommGroup V] [Module ℂ V]
  (b : Module.Basis I ℂ V) (rho : I → Irr G) (eps : I → ℂ)
  (hinj : Function.Injective rho) (hsurj : Function.Surjective rho)
  (heps : ∀ i, eps i * eps i=1)

include hinj hsurj heps

theorem induced_representation (H : Subgroup G)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (R : Representation ℂ H W) :
    evaluation b rho eps (coordinates b rho eps (inducedCharacterFunction H R.character)) =
      inducedCharacterFunction H R.character := by
  letI : Fintype G := Fintype.ofFinite _
  have hv := evaluation_coordinates_representation b rho eps hinj hsurj heps
    (Representation.coind H.subtype R)
  rw [coind_character_eq_inducedCharacterFunction] at hv
  exact hv

theorem induced_inflation (H : Subgroup G) {L : Type} [Group L] [Finite L]
    (pi : H →* L) (eta : Irr L) :
    evaluation b rho eps (coordinates b rho eps
      (inducedCharacterFunction H (fun q => eta (pi q)))) =
      inducedCharacterFunction H (fun q => eta (pi q)) := by
  have hv := induced_representation b rho eps hinj hsurj heps H
    (eta.realization.representation.comp pi)
  change evaluation b rho eps (coordinates b rho eps
      (inducedCharacterFunction H (fun q => eta.realization.character (pi q)))) =
      inducedCharacterFunction H (fun q => eta.realization.character (pi q)) at hv
  simpa only [Irr.realization_character] using hv

end Feit.SignedInducedCharacterCoordinatesR6
