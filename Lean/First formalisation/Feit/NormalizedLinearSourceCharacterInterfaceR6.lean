import Feit.GeometricSourceLinearTorusR6
import Feit.ActualSourceScalarLabelsR5
import Feit.FullGreenFormulaCharactersR4

/-! PROPOSED EXTERNAL INTERFACE, PENDING exact source review, independent
pre-use review and root registration. No manuscript consumer is authorized
by this declaration. No source-map or evaluation-input inhabitant is
constructed or asserted.

The actual cycle coordinates are constructed. A fixed source map is Type
data whose interpretation as the published normalized parametrization is
the separately reviewed external U contract, not a vacuous Prop tag. The
separate E2 proposition is universal over all positive ranks, original
source labels and actual matrices. The map parameters p, psi and the
constructed coordinates are explicit even though its character field does
not computationally use them.

The source map uses DIRECT Schur indices. The public Weyl-indexed formula
therefore receives the explicit componentwise transpose. The proposed
source application must still expose rho = U.character at the original
published label; arbitrary-rho association is not inferred. The one adapter
below is only Irr extensionality from the explicit E2 hypothesis.

Finite carrier data assert neither algebraic F-splitness nor maximality.
Source proposal: source-next/NormalizedSourceCharacterInterfaceR6.proposal.lean;
Macdonald IV(4.1), IV(6.8), subject to the pending exact interface reviews. -/

noncomputable section
namespace Feit.NormalizedLinearSourceCharacterInterfaceR6
open FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteDualSchurPolynomialsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

structure LinearTorusCoordinates where
  embedding : (n : ℕ) → (mu : LinearLabels F L n) →
    GeometricSourceTorusTermsR6.Torus (scalarFrobenius F L) (commonLevel n) n mu →*
      (Matrix (Fin n) (Fin n) F)ˣ
  injective : ∀ n mu, Function.Injective (embedding n mu)

/-- Actual finite matrix coordinates; no source-character input is used. -/
def actualLinearTorusCoordinates : LinearTorusCoordinates F L where
  embedding := GeometricSourceLinearTorusR6.embedding F L
  injective := GeometricSourceLinearTorusR6.embedding_injective F L

/-- Fixed full source-map data. Its published U interpretation is external
and pending; this structure alone does not establish that interpretation. -/
structure LinearSourceMap (p : ℕ)
    (rootConvention : SourceFiniteFieldConventionR5.Convention L p)
    (coordinates : LinearTorusCoordinates F L) where
  character : (n : ℕ) → 0 < n → LinearScalarLabels F L n →
    Irr ((Matrix (Fin n) (Fin n) F)ˣ)

/-- Proposed universal E2 formula, with direct-to-Weyl transpose explicit. -/
def LinearPublishedEvaluation (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
    (coordinates : LinearTorusCoordinates F L)
    (U : LinearSourceMap F L p psi coordinates) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (alpha : LinearScalarLabels F L n)
    (g : (Matrix (Fin n) (Fin n) F)ˣ),
    U.character n hn alpha g =
      FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n
        (transposeLinearLabel F L n (linearLabelsEquiv F L p psi n alpha)) g

/-- Local derived adapter only. The proposed E2 hypothesis remains explicit. -/
theorem character_eq_canonical (p : ℕ) [Fact p.Prime] [CharP L p]
    (psi : SourceFiniteFieldConventionR5.Convention L p)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
    (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
    (coordinates : LinearTorusCoordinates F L)
    (U : LinearSourceMap F L p psi coordinates)
    (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan coordinates U)
    (n : ℕ) (hn : 0 < n) (alpha : LinearScalarLabels F L n) :
    U.character n hn alpha =
      FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L n hn
        (transposeLinearLabel F L n (linearLabelsEquiv F L p psi n alpha)) :=
  FullGreenFormulaCharactersR4.linearCharacter_unique h hb hJordan hGL F L n hn
    (transposeLinearLabel F L n (linearLabelsEquiv F L p psi n alpha))
    (U.character n hn alpha) (hE2 n hn alpha)

end Feit.NormalizedLinearSourceCharacterInterfaceR6
