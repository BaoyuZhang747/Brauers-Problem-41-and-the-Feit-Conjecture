import Feit.FiniteGreenMatrixValuesR3
import Feit.CharacterTypes

/-! Proposed universal published Green/Thiem--Vinroot character comparison.

The positive-rank range is explicit. All scalar orbits, primary partitions,
specialized normalized Hall--Littlewood basis coordinates and the usual-label
transpose/sign are the actual constructions imported above. The conclusion
is an actual irreducible ordinary character with the exact pointwise values.
No family of characters, label map, class map, rationality premise or source
multiplicity premise is supplied. This file defines propositions only; it
declares no axiom or inhabitant. Source acceptance and independent audit are
recorded separately from kernel checking of these definitions.

Reference scope: Macdonald (1995), second edition, IV.4 (4.1),(4.4),(4.5),
printed276-278, and IV.6 (6.8), printed285-286. Thiem--Vinroot (2007),
Section4.1 (4.1)-(4.5), printed714-716, Corollary4.3 and its following remark,
printed720-721, and Theorem5.1, printed721-722. The usual-label identification
is a reference qualification of these formula-defined characters; no
pre-existing Lean predicate for unipotent labels is asserted here. -/

noncomputable section
namespace Feit.GreenCharacterFormulaInputR3
open FiniteGreenMatrixValuesR3 PartitionJordanStringsR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

/-- Only the cardinality of `Fin n` is rewritten; the matrix and usual
Young-diagram label are unchanged. -/
def linearValueN (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hJordan : NilpotentJordanBasisInput.{0,0}) (n : ℕ) :
    PartitionOf n → (Matrix (Fin n) (Fin n) F)ˣ → ℚ := by
  simpa only [Fintype.card_fin] using
    (linearValue h hb F L hJordan (I := Fin n))

/-- General positive-rank GL comparison, with the constructed value formula.
No inhabitant is supplied. -/
def LinearCharacterFormulaInput (hJordan : NilpotentJordanBasisInput.{0,0}) : Prop :=
  ∀ (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (n : ℕ), 0 < n → ∀ lam : PartitionOf n,
      ∃ χ : Irr ((Matrix (Fin n) (Fin n) F)ˣ),
        ∀ g, χ g = (linearValueN h hb F L hJordan n lam g : ℂ)

/-- General positive-rank standard GU comparison. The genuine finite
quadratic extension, algebraically closed algebraic ambient field and actual
embedding remain visible. No inhabitant is supplied. -/
def UnitaryCharacterFormulaInput (hJordan : NilpotentJordanBasisInput.{0,0}) : Prop :=
  ∀ (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (n : ℕ), 0 < n → ∀ lam : PartitionOf n,
      ∃ χ : Irr (standardGU F K hquad n),
        ∀ g, χ g = (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ)

end Feit.GreenCharacterFormulaInputR3
