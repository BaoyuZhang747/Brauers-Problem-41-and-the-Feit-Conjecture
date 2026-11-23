import Feit.FullGreenFormulaCharactersR4

/-! Proposed general full-dual character classification inputs.

These separate propositions assert injectivity of the literal fixed GL/GU
formula functions and exhaustion by the already-defined actual GL/GU
irreducible-character maps. They strengthen the R4 existence-only inputs and
therefore require their own exact source and standards approval before use.
The fixed formulas, genuine bounded dual-character labels, componentwise
partition transpose, GL/GU normalization and positive-rank conventions are the
ones in FullGreenFormulaCharactersR4. The supplied R4 existence proofs provide
the maps; no arbitrary family or alternative parametrization is an argument.

Proposed reference support under independent review:
GL: Macdonald (1995), IV.4 (4.1), printed 276; Schur basis, printed 278;
IV.6 (6.8), printed 286.
GU: Thiem--Vinroot (2007), Propositions 4.1--4.2, printed 716;
Corollary 4.3, printed 720; transpose remark, printed 721;
Theorem 5.1, printed 721--722. The last theorem fixes the irreducible sign;
the cited basis statements supply classification.
See resume5-full-dual-classification-reference-review.json. The full-formula
comparison and corrected norm/inverse-limit qualifications retained by the R4
contract still apply. This file supplies neither an axiom nor an inhabitant.

There is no source scalar/prime-to-p-root interpretation, determinant or Galois
covariance input, selftwist statement, field assertion, restriction/constituent
claim, or manuscript theorem among these parameters or conclusions.
-/

noncomputable section
namespace Feit.FullGreenFormulaClassificationInputR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open NilpotentJordanBasisInputR3 FiniteTorusDualLabelsR3
open FiniteDualGreenMatrixValuesR4

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

/-- Proposed injectivity of the literal GL formula as a matrix-value function.
This half does not need an irreducible realization or an exhaustion premise. -/
def LinearFormulaInjectivityInput : Prop :=
  ∀ (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (n : ℕ), 0 < n →
      Function.Injective (linearValueN h hb F L hJordan n)

/-- Proposed injectivity of the literal standard GU formula function, retaining
the quadratic extension and its actual embedding. -/
def UnitaryFormulaInjectivityInput : Prop :=
  ∀ (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (n : ℕ), 0 < n →
      Function.Injective (unitaryValue h hb F K L hquad e hJordan n)

/-- Proposed GL exhaustion only. The map is the exact canonical actual Irr map
already supplied by the sign-specific R4 existence comparison. -/
def LinearCharacterExhaustionInput
    (hGL : LinearCharacterFormulaInput h hb hJordan) : Prop :=
  ∀ (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (n : ℕ) (hn : 0 < n),
      Function.Surjective (linearCharacter h hb hJordan hGL F L n hn)

/-- Proposed GU exhaustion only, without an injectivity premise. -/
def UnitaryCharacterExhaustionInput
    (hGU : UnitaryCharacterFormulaInput h hb hJordan) : Prop :=
  ∀ (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (n : ℕ) (hn : 0 < n),
      Function.Surjective (unitaryCharacter h hb hJordan hGU F K L hquad e n hn)

end Feit.FullGreenFormulaClassificationInputR5
