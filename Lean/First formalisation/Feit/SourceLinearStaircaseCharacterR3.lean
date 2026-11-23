import Feit.GreenFormulaRestrictionsR3
import Feit.StandardLinearCharacterCoordinatesR3
import Feit.StaircaseDimensionR3

/-! The canonical formula-labelled staircase character on the
original centered-string special linear group. The explicit universal Green
and generated-unipotent restriction inputs supply genuine irreducibility.
The actual coordinate equivalence preserves the exact restriction and field.
No choice of an original character, rationality, or multiplicity is assumed. -/

noncomputable section
namespace Feit.SourceLinearStaircaseCharacterR3
open HallLittlewoodIntegralBasisInputR3 GreenCharacterFormulaInputR3
open GreenUnipotentRestrictionInputR3 NilpotentJordanBasisInputR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StaircaseInductionRestrictionR3 StandardLinearCharacterCoordinatesR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
    (hJordan : NilpotentJordanBasisInput.{0,0})
    (hGL : LinearCharacterFormulaInput h hb hJordan)
    (hres : LinearUnipotentRestrictionInput h hb hJordan)
    (K L : Type) [Field K] [Finite K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    (a : ℕ) (ha : 2 ≤ a)

def character : Irr (Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K) :=
  pullbackCharacter K (uniformLengths 1 a) (dimension a) rfl
    (GreenFormulaRestrictionsR3.linearRestriction h hb hJordan hGL hres K L
      (dimension a) (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a))

theorem character_restriction (g : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K) :
    character h hb hJordan hGL hres K L a ha g =
      GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL K L (dimension a)
        (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a)
          (StandardLinearRestrictionPairingR3.specialInclusion K
            (uniformLengths 1 a) (dimension a) rfl g) :=
  pullbackCharacter_restriction K (uniformLengths 1 a) (dimension a) rfl _ _
    (GreenFormulaRestrictionsR3.linearRestriction_apply h hb hJordan hGL hres K L
      (dimension a) (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a)) g

theorem character_value (g : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K) :
    character h hb hJordan hGL hres K L a ha g =
      (linearValueN h hb K L hJordan (dimension a) (partition a)
        (StandardLinearRestrictionPairingR3.specialInclusion K
          (uniformLengths 1 a) (dimension a) rfl g) : ℂ) :=
  character_restriction h hb hJordan hGL hres K L a ha g

theorem character_field : (character h hb hJordan hGL hres K L a ha).field = ⊥ :=
  (pullbackCharacter_field K (uniformLengths 1 a) (dimension a) rfl _).trans
    (GreenFormulaRestrictionsR3.linearRestriction_field h hb hJordan hGL hres K L
      (dimension a) (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a))

theorem character_unique
    (χ : Irr (Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K))
    (hχ : ∀ g, χ g =
      (linearValueN h hb K L hJordan (dimension a) (partition a)
        (StandardLinearRestrictionPairingR3.specialInclusion K
          (uniformLengths 1 a) (dimension a) rfl g) : ℂ)) :
    χ = character h hb hJordan hGL hres K L a ha :=
  Irr.ext (fun g => (hχ g).trans (character_value h hb hJordan hGL hres K L a ha g).symm)

end Feit.SourceLinearStaircaseCharacterR3
