import Feit.NormalizedUnitarySourceCharacterInterfaceR6
import Feit.FullGreenFormulaClassificationInputR5

/-! Derived exhaustion under the exact registered GU U/E2 contract2585a7f1.
Surjectivity follows from the universal E2 comparison and the previously
registered sign-specific full Green exhaustion. The preimage is the literal
same-psi inverse scalar-label map of the transposed canonical target.
No injectivity, new exhaustion input or caller-specific label premise is used.
The published interpretation applies only to the registered actual coordinates;
the generic coordinate argument below is a formal conditional statement. -/

noncomputable section
namespace Feit.NormalizedUnitarySourceExhaustionR6
open NormalizedUnitarySourceCharacterInterfaceR6
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteDualSchurPolynomialsR3

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.UnitaryCharacterExhaustionInput h hb hJordan hGU)
  (coordinates : UnitaryTorusCoordinates F K L hquad)
  (U : UnitarySourceMap F K L hquad e p psi coordinates)
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan coordinates U)

include hE2

theorem exact_canonical_preimage (n : ℕ) (hn : 0<n) (mu : UnitaryLabels F L n) :
    U.character n hn
      ((unitaryLabelsEquiv F L p psi n).symm (transposeUnitaryLabel F L n mu))=
        FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e n hn mu := by
  rw [character_eq_canonical F K L hquad e p psi h hb hJordan hGU coordinates U hE2,
    Equiv.apply_symm_apply,FiniteDualGreenMatrixValuesR4.transposeUnitaryLabel_involutive]

include hEx in
theorem surjective (n : ℕ) (hn : 0<n) : Function.Surjective (U.character n hn) := by
  intro rho
  obtain ⟨mu,hmu⟩ := hEx F K L hquad e n hn rho
  exact ⟨(unitaryLabelsEquiv F L p psi n).symm (transposeUnitaryLabel F L n mu),
    (exact_canonical_preimage F K L hquad e p psi h hb hJordan hGU coordinates U hE2 n hn mu).trans hmu⟩

end Feit.NormalizedUnitarySourceExhaustionR6
