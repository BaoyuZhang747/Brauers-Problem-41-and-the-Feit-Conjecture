import Feit.GreenFormulaCharactersR3
import Feit.FiniteGreenRationalRestrictionR3

/-! Actual value fields of the canonical formula-defined GL/GU irreducible
characters. Their rationality is a proved consequence of the constructed
rational values. Only the accepted general formula comparison is supplied;
no rationality or restriction conclusion is an input. -/

noncomputable section
namespace Feit.GreenFormulaCharacterFieldsR3
open GreenCharacterFormulaInputR3 GreenFormulaCharactersR3
open PartitionJordanStringsR3 NilpotentJordanBasisInputR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

theorem linearCharacter_field
    (hGL : LinearCharacterFormulaInput h hb hJordan)
    (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (n : ℕ) (hn : 0 < n) (lam : PartitionOf n) :
    (linearCharacter h hb hJordan hGL F L n hn lam).field = ⊥ :=
  FiniteGreenRationalRestrictionR3.field_eq_bot_of_values _ _
    (linearCharacter_apply h hb hJordan hGL F L n hn lam)

theorem unitaryCharacter_field
    (hGU : UnitaryCharacterFormulaInput h hb hJordan)
    (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (n : ℕ) (hn : 0 < n) (lam : PartitionOf n) :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field = ⊥ :=
  FiniteGreenRationalRestrictionR3.field_eq_bot_of_values _ _
    (unitaryCharacter_apply h hb hJordan hGU F K L hquad e n hn lam)

end Feit.GreenFormulaCharacterFieldsR3
