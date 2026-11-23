import Feit.CharacterFieldAbsoluteHelperR12

/-! The actual passed multiplicity-one equality is supplied to a separately
compiled specialized helper. This consumer stays WORK-only until that helper
has independent DIRECT and complete actual-type/SAME-data acceptance. The
inferred conjunction itself also requires those gates before the final model. -/
noncomputable section
namespace Feit.CharacterFieldMultiplicityR12
open Representation

variable {G : Type} [Group G] [Fintype G]
variable (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)
  {ι : Type} [Fintype ι] [DecidableEq ι]

def absolutely_irreducible_of_multiplicity_one
    (R : Representation k G (ι → k)) [IsIrreducible R]
    (hm : multiplicity k χ R = 1) :=
  let hc := character_eq_of_multiplicity_one k χ hχ R hm
  let hi := coordinate_irreducible_of_irr_character k χ R hc
  And.intro hi hc

end Feit.CharacterFieldMultiplicityR12
