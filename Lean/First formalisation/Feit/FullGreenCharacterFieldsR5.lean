import Feit.FullGreenFormulaCharactersR4
import Feit.DualGreenValueFieldR4

/-! Field upper bounds for the canonical actual full-dual GL/GU irreducible
characters. The literal character-field/matrix-value identities compose with
the previously proved supported torus-character field bounds.

The full Green comparison, Hall--Littlewood divisibility/basis, and nilpotent
Jordan inputs remain explicit. No input is inhabited here. In particular these
are upper bounds for actual ambient irreducible characters; they do not give
reverse containment, source fixed-scalar labels, parameter injectivity, or the
field of an individual SL/SU constituent. -/

noncomputable section
namespace Feit.FullGreenCharacterFieldsR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FiniteTorusDualLabelsR3 FiniteTorusCharacterFourierR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3
open DualSchurCoefficientFieldR4 DualGreenValueFieldR4
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n) (lam : LinearLabels F L n)

theorem linearCharacter_field_le_support :
    (linearCharacter h hb hJordan hGL F L n hn lam).field ≤
      supportField (scalarFrobenius F L) (commonLevel n) n lam.val := by
  rw [linearCharacter_field]
  exact linearValueN_field_le h hb F L hJordan n lam

theorem linearCharacter_field_le_cyclotomic :
    (linearCharacter h hb hJordan hGL F L n hn lam).field ≤
      cyclotomicField (Nat.card (fixedTorus (scalarFrobenius F L) (commonLevel n))) :=
  (linearCharacter_field_le_support h hb hJordan hGL F L n hn lam).trans
    (supportField_le_cyclotomic _ _ _ _)

/-- Any field containing all actual supported torus-character values contains
the actual ambient irreducible character field. -/
theorem linearCharacter_field_le (E : IntermediateField ℚ ℂ)
    (hE : ∀ o, 0 < (lam.val o).card → ∀ x,
      (FiniteTorusMinimalCharacterR3.representative
        (scalarFrobenius F L) (commonLevel n) n o x : ℂ) ∈ E) :
    (linearCharacter h hb hJordan hGL F L n hn lam).field ≤ E :=
  (linearCharacter_field_le_support h hb hJordan hGL F L n hn lam).trans
    ((supportField_le_iff _ _ _ _ E).mpr hE)

theorem linearCharacter_value_mem_support (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearCharacter h hb hJordan hGL F L n hn lam g ∈
      supportField (scalarFrobenius F L) (commonLevel n) n lam.val :=
  linearCharacter_field_le_support h hb hJordan hGL F L n hn lam
    (mem_characterField _ g)
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n) (lam : UnitaryLabels F L n)

theorem unitaryCharacter_field_le_support :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field ≤
      supportField (inverseFrobenius F L) (commonLevel n) n lam.val := by
  rw [unitaryCharacter_field]
  exact unitaryValue_field_le h hb F K L hquad e hJordan n lam

theorem unitaryCharacter_field_le_cyclotomic :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field ≤
      cyclotomicField (Nat.card (fixedTorus (inverseFrobenius F L) (commonLevel n))) :=
  (unitaryCharacter_field_le_support h hb hJordan hGU F K L hquad e n hn lam).trans
    (supportField_le_cyclotomic _ _ _ _)

theorem unitaryCharacter_field_le (E : IntermediateField ℚ ℂ)
    (hE : ∀ o, 0 < (lam.val o).card → ∀ x,
      (FiniteTorusMinimalCharacterR3.representative
        (inverseFrobenius F L) (commonLevel n) n o x : ℂ) ∈ E) :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field ≤ E :=
  (unitaryCharacter_field_le_support h hb hJordan hGU F K L hquad e n hn lam).trans
    ((supportField_le_iff _ _ _ _ E).mpr hE)

theorem unitaryCharacter_value_mem_support (g : standardGU F K hquad n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam g ∈
      supportField (inverseFrobenius F L) (commonLevel n) n lam.val :=
  unitaryCharacter_field_le_support h hb hJordan hGU F K L hquad e n hn lam
    (mem_characterField _ g)
end Unitary

end Feit.FullGreenCharacterFieldsR5
