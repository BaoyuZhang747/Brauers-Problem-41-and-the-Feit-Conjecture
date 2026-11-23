import Feit.ConductorWidthUnitaryCanonDet
import Feit.ConductorWidthUnitaryKappaIrred
import Feit.ConductorWidthUnitarySmallCanonical

/-! Final actual small-character identification on the shared κ-space.
The actual canonical multiplicity is proved in CanonDet, so no degree,
occurrence, rationality or character-identification premise remains. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthUnitaryCanonical

variable (q : ℕ) [Fact q.Prime] (hq : Admissible q)

theorem kappaSpace_finrank : Module.finrank ℂ (kappaSpace q hq) = q * (q - 1) := by
  have hd := kappaSpace_dimension_multiplicity q hq
  rw [kappa_multiplicity] at hd
  have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 3) (admissible_ge_three hq)
  exact_mod_cast (show (Module.finrank ℂ (kappaSpace q hq) : ℤ) = (q * (q - 1) : ℕ) by
    simpa only [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one] using hd)

theorem kappaOrdinary_small_degree : (kappaOrdinary q hq).degree = q * (q - 1) :=
  (kappaOrdinary_degree q hq).trans (kappaSpace_finrank q hq)

theorem kappaRepresentation_character_eq_small :
    (kappaRepresentation q hq).character = (smallSUCharacter q hq).character :=
  (kappaOrdinary_character q hq).symm.trans
    (canonical_small_character_eq q hq (kappaOrdinary q hq)
      (kappaOrdinary_small_degree q hq) (kappaOrdinary_occurs q hq))

theorem kappaRepresentation_rational :
    ∀ s, ∃ r : ℚ, (kappaRepresentation q hq).character s = (r : ℂ) := by
  rw [kappaRepresentation_character_eq_small]
  exact smallSU_rational q hq

theorem kappaRepresentation_field : characterField (kappaRepresentation q hq).character = ⊥ := by
  rw [kappaRepresentation_character_eq_small]
  exact smallSU_field q hq

theorem kappaRepresentation_faithful : Function.Injective (kappaRepresentation q hq) := by
  letI := (smallSUCharacter q hq).irreducible
  letI := kappaRepresentation_irreducible q hq
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq
    (smallSUCharacter q hq).representation (kappaRepresentation q hq)
    (kappaRepresentation_character_eq_small q hq).symm
  exact ConductorWidth.representation_injective_of_equiv e (smallSU_faithful q hq)

theorem kappaOrdinary_primitive : (kappaOrdinary q hq).IsPrimitive :=
  (canonical_small_properties q hq (kappaOrdinary q hq)
    (kappaOrdinary_small_degree q hq) (kappaOrdinary_occurs q hq)).2.2.2

end Feit.ConductorWidthWeil
