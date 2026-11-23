import Feit.FiniteDualGreenMatrixValuesR4
import Feit.CharacterTypes

/-! Exact existence-only full-dual Green/Thiem--Vinroot comparison propositions.

These are universal published mathematical inputs, indexed by genuine bounded
orbits of actual complex torus characters. Every value is the fixed constructed
Fourier/Schur coordinate at the canonical actual matrix primary index. No free
family, class labelling, scalar-dual map, or source manuscript conclusion is an
argument. The definitions provide neither an axiom nor an inhabitant.

Reference contract: outputs/formalisation/resume4-full-dual-green-reference-contract.json.
GL: Macdonald (1995), second edition, IV.2; IV.4 (4.1),(4.4),(4.5),
printed 276--278; IV.6 (6.8), printed 286.
GU: Thiem--Vinroot (2007), Sections 2.1--2.2; Proposition 3.1 and Lemma 3.1;
(4.4)--(4.5), printed 715; Theorem 4.1, printed 718; Corollary 4.3,
printed 720; transpose remark and Theorem 5.1, printed 721--722.
The corrected norm uses F^(r*i), as in the preserved reference erratum.

The public labels use componentwise transpose. GL has no global sign; GU has
(-1)^(floor(n/2)+sum degree*n(transpose(label))) and class basis Q=-q.
This does not identify the labels with the manuscript's scalar support under
its fixed prime-to-p root isomorphism, and asserts no parameter bijection,
field, restriction, multiplicity, or staircase result.
-/

noncomputable section
namespace Feit.FullGreenCharacterFormulaInputR4
open FiniteTorusDualLabelsR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

/-- The exact constructed full-dual formula affords an actual irreducible
ordinary GL character in every positive rank. No inhabitant is supplied. -/
def LinearCharacterFormulaInput (hJordan : NilpotentJordanBasisInput.{0,0}) : Prop :=
  ∀ (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (n : ℕ), 0 < n → ∀ lam : LinearLabels F L n,
      ∃ χ : Irr ((Matrix (Fin n) (Fin n) F)ˣ),
        ∀ g, χ g = FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n lam g

/-- The exact constructed full-dual formula affords an actual irreducible
ordinary standard GU character in every positive rank and characteristic.
The quadratic extension and its actual embedding remain explicit. -/
def UnitaryCharacterFormulaInput (hJordan : NilpotentJordanBasisInput.{0,0}) : Prop :=
  ∀ (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (n : ℕ), 0 < n → ∀ lam : UnitaryLabels F L n,
      ∃ χ : Irr (standardGU F K hquad n),
        ∀ g, χ g = FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g

end Feit.FullGreenCharacterFormulaInputR4
