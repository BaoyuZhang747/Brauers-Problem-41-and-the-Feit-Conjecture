import Feit.ConductorWidthUnitaryCanonChar
import Feit.ConductorWidthUnitaryKappaSpace

/-! Irreducibility and occurrence on the one shared literal quadratic
projector image. No replacement carrier or central-label identification
is introduced. The smaller-degree calculation is a separate theorem. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime] (hq : Admissible q)

theorem kappaRepresentationGU_irreducible :
    Representation.IsIrreducible (kappaRepresentationGU q hq) :=
  ConductorWidthUnitaryCanonical.component_irreducible q hq (kappaIrr q hq)

theorem kappaRepresentation_irreducible :
    Representation.IsIrreducible (kappaRepresentation q hq) :=
  ConductorWidthUnitaryCanonical.special_irreducible q hq (kappaIrr q hq)

theorem kappaRepresentation_occurs :
    characterInnerProduct (kappaRepresentation q hq).character
      (fun s => (sympWeilRepresentation q hq).character
        (unitarySymp q (specialInclusion q s))) ≠ 0 :=
  ConductorWidthUnitaryCanonical.special_occurs q hq (kappaIrr q hq)

theorem kappaSpace_dimension_multiplicity :
    (Module.finrank ℂ (kappaSpace q hq) : ℤ) =
      ConductorWidthUnitaryCanonical.multiplicity q hq (kappaIrr q hq) :=
  ConductorWidthCentralHom.rank_eq_coefficient (sympWeilRestriction q hq)
    (scalarHom q) (scalarHom_injective q) (scalarHom_range_central q)
    (kappaIrr q hq) (kappaIrr_degree q hq)

theorem kappaSpace_finrank_pos : 0 < Module.finrank ℂ (kappaSpace q hq) := by
  have hp := ConductorWidthUnitaryCanonical.multiplicity_positive q hq (kappaIrr q hq)
  rw [← kappaSpace_dimension_multiplicity q hq] at hp
  exact_mod_cast hp

def kappaOrdinary : OrdinaryIrreducibleCharacter (SU3 q) :=
  .ofRepresentation (kappaRepresentation q hq) (kappaRepresentation_irreducible q hq)

theorem kappaOrdinary_character :
    (kappaOrdinary q hq).character = (kappaRepresentation q hq).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

theorem kappaOrdinary_degree :
    (kappaOrdinary q hq).degree = Module.finrank ℂ (kappaSpace q hq) := rfl

theorem kappaOrdinary_occurs :
    characterInnerProduct (kappaOrdinary q hq).character
      (fun s => (sympWeilRepresentation q hq).character
        (unitarySymp q (specialInclusion q s))) ≠ 0 := by
  rw [kappaOrdinary_character]
  exact kappaRepresentation_occurs q hq

end Feit.ConductorWidthWeil
