import Feit.GeometricSourceUnitaryTorusR6
import Feit.ActualSourceScalarLabelsR5
import Feit.FullGreenFormulaCharactersR4

/-! PROPOSED EXTERNAL INTERFACE, PENDING exact source review, independent
pre-use review and root registration. No manuscript consumer is authorized
by this declaration. No source-map or evaluation-input inhabitant is
constructed or asserted.

The actual odd/even cycle coordinates are constructed, using only the
separately registered universal Hermitian classification for the odd
trace-form standardization. The fixed Type-valued source map has the
separately reviewed external U interpretation. Its e, p, psi and coordinate
parameters are explicit even though its character field does not use them
computationally. The E2 proposition quantifies all positive ranks, original
source labels and actual unitary matrices.

U uses the SAME original SFV scalar partition alpha. The public formula
receives the explicit componentwise transpose, giving the direct signed
Schur expression S_alpha in the Thiem--Vinroot convention. Applications
must retain literal rho = U.character at the original label. No arbitrary
rho association, algebraic maximality or field splitness is inferred. -/

noncomputable section
namespace Feit.NormalizedUnitarySourceCharacterInterfaceR6
open FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 FiniteDualSchurPolynomialsR3
open CenteredStandardUnitaryGroupR3

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2)

structure UnitaryTorusCoordinates where
  embedding : (n : ℕ) → (mu : UnitaryLabels F L n) →
    GeometricSourceTorusTermsR6.Torus (inverseFrobenius F L) (commonLevel n) n mu →*
      standardGU F K hquad n
  injective : ∀ n mu, Function.Injective (embedding n mu)

/-- Actual finite matrix coordinates; no source-character input is used. -/
def actualUnitaryTorusCoordinates (e : K →ₐ[F] L)
    (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad) :
    UnitaryTorusCoordinates F K L hquad where
  embedding := GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove
  injective := GeometricSourceUnitaryTorusR6.embedding_injective F K L hquad e hGrove

/-- Fixed full source-map data; its published U interpretation is external
and pending, not established by this structure alone. -/
structure UnitarySourceMap (e : K →ₐ[F] L) (p : ℕ)
    (rootConvention : SourceFiniteFieldConventionR5.Convention L p)
    (coordinates : UnitaryTorusCoordinates F K L hquad) where
  character : (n : ℕ) → 0 < n → UnitaryScalarLabels F L n →
    Irr (standardGU F K hquad n)

/-- Proposed universal E2 formula with the source-to-public transpose explicit. -/
def UnitaryPublishedEvaluation (e : K →ₐ[F] L)
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
    (coordinates : UnitaryTorusCoordinates F K L hquad)
    (U : UnitarySourceMap F K L hquad e p psi coordinates) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (alpha : UnitaryScalarLabels F L n)
    (g : standardGU F K hquad n),
    U.character n hn alpha g =
      FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n
        (transposeUnitaryLabel F L n (unitaryLabelsEquiv F L p psi n alpha)) g

/-- Local extensionality adapter; proposed E2 remains an explicit premise. -/
theorem character_eq_canonical (e : K →ₐ[F] L)
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
    (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
    (coordinates : UnitaryTorusCoordinates F K L hquad)
    (U : UnitarySourceMap F K L hquad e p psi coordinates)
    (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan coordinates U)
    (n : ℕ) (hn : 0 < n) (alpha : UnitaryScalarLabels F L n) :
    U.character n hn alpha =
      FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e n hn
        (transposeUnitaryLabel F L n (unitaryLabelsEquiv F L p psi n alpha)) :=
  FullGreenFormulaCharactersR4.unitaryCharacter_unique h hb hJordan hGU F K L hquad e n hn
    (transposeUnitaryLabel F L n (unitaryLabelsEquiv F L p psi n alpha))
    (U.character n hn alpha) (hE2 n hn alpha)

end Feit.NormalizedUnitarySourceCharacterInterfaceR6
