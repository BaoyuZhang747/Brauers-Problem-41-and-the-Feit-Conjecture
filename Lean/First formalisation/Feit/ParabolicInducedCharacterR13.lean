import Feit.ParabolicLeviProjectionR13
import Feit.InducedRepresentation
import Feit.CharacterFieldMultiplicityR12

/-! The literal character and field consequences for an original parabolic.
The coefficient representation is any actual model of the same theta.
Irreducibility of the coinduced carrier is derived from the manuscript's
irreducible induced character, not supplied as an additional assumption. -/
noncomputable section
namespace Feit.ParabolicInducedCharacterR13
open ParabolicLeviProjectionR13

variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (theta : Irr L) (tau : Representation ℂ L V)
  (htau : tau.character = (theta : L → ℂ))

include htau in
theorem inflated_character :
    Representation.character (tau.comp (projection P L U hLP hUP hdis hfactor)) =
      fun p => theta (projection P L U hLP hUP hdis hfactor p) := by
  funext p
  change tau.character (projection P L U hLP hUP hdis hfactor p) = _
  exact congrFun htau _

include htau in
theorem coind_character :
    (Representation.coind P.subtype
      (tau.comp (projection P L U hLP hUP hdis hfactor))).character =
      inducedCharacterFunction P
        (fun p => theta (projection P L U hLP hUP hdis hfactor p)) := by
  rw [coind_character_eq_inducedCharacterFunction,
    inflated_character P L U hLP hUP hdis hfactor theta tau htau]

variable (chi : Irr G)
  (hchi : (chi : G → ℂ) = inducedCharacterFunction P
    (fun p => theta (projection P L U hLP hUP hdis hfactor p)))

include htau hchi in
theorem coind_irreducible : Representation.IsIrreducible
    (Representation.coind P.subtype
      (tau.comp (projection P L U hLP hUP hdis hfactor))) := by
  apply CharacterFieldMultiplicityR12.irreducible_of_irr_character chi
  exact (coind_character P L U hLP hUP hdis hfactor theta tau htau).trans hchi.symm

include hchi in
theorem field_le : chi.field ≤ theta.field := by
  change characterField (chi : G → ℂ) ≤ characterField (theta : L → ℂ)
  rw [hchi]
  exact (characterField_induced_le P _).trans
    (characterField_comp_le (theta : L → ℂ)
      (projection P L U hLP hUP hdis hfactor))

end Feit.ParabolicInducedCharacterR13
