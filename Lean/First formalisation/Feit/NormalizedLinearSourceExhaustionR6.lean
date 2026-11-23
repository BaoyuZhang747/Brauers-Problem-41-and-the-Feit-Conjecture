import Feit.NormalizedLinearSourceCharacterInterfaceR6
import Feit.FullGreenFormulaClassificationInputR5
import Feit.SourceScalarDirectIndexEquivR6

/-! Surjectivity of the fixed published source map is derived from its
explicit universal value comparison and the previously registered full
Green exhaustion. The actual finite labels, original psi and exact
componentwise transpose are retained. No new exhaustion input or
caller-specific HasLabel premise is introduced. -/

noncomputable section
namespace Feit.NormalizedLinearSourceExhaustionR6
open NormalizedLinearSourceCharacterInterfaceR6
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteDualSchurPolynomialsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.LinearCharacterExhaustionInput h hb hJordan hGL)
  (coordinates : LinearTorusCoordinates F L)
  (U : LinearSourceMap F L p psi coordinates)
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan coordinates U)

include hE2

theorem exact_canonical_preimage (n : ℕ) (hn : 0<n) (mu : LinearLabels F L n) :
    U.character n hn
      ((linearLabelsEquiv F L p psi n).symm (transposeLinearLabel F L n mu))=
        FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L n hn mu := by
  rw [character_eq_canonical F L p psi h hb hJordan hGL coordinates U hE2,
    SourceScalarDirectIndexEquivR6.exact_preimage]

include hEx in
theorem surjective (n : ℕ) (hn : 0<n) : Function.Surjective (U.character n hn) := by
  intro rho
  obtain ⟨mu,hmu⟩ := hEx F L n hn rho
  exact ⟨(linearLabelsEquiv F L p psi n).symm (transposeLinearLabel F L n mu),
    (exact_canonical_preimage F L p psi h hb hJordan hGL coordinates U hE2 n hn mu).trans hmu⟩

end Feit.NormalizedLinearSourceExhaustionR6
