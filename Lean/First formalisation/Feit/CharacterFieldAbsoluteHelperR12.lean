import Feit.CharacterFieldMultiplicityR12

/-! A separately compiled partial application on the actual coordinate carrier.
Its inferred forall-character-equality type is a DIRECT proof target, requiring
complete actual-type and SAME k/chi/R review before any consumer is admitted. -/
noncomputable section
namespace Feit.CharacterFieldMultiplicityR12
open Representation

variable {G : Type} [Group G] [Fintype G]
variable (k : IntermediateField ℚ ℂ) (χ : Irr G)
  {ι : Type} [Fintype ι] [DecidableEq ι]

def coordinate_irreducible_of_irr_character (R : Representation k G (ι → k)) :=
  irreducible_of_irr_character (V := ι → ℂ) χ (coordinateScalarExtension k.subtype R)

end Feit.CharacterFieldMultiplicityR12
