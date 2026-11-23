import Feit.StandardLinearQuotientGenerationInputR3
import Feit.StandardUnitaryQuotientGenerationInputR3

/-! Narrow universal old-background inputs for the actual finite SL and SU
matrix groups and their quotients by the whole center. Kleidman--Liebeck
(1990), Theorem 2.1.3 (printed p.16), gives projective simplicity; Proposition
2.9.3 (printed p.46) identifies the whole center in the insoluble cases.
Perfectness is the explicit observation immediately before Corollary 2.10.7
(printed p.51), with the soluble exceptions listed in Proposition 2.9.2
(printed p.46). In matrix dimension at least three, the relevant unitary
exception is SU_3(2), excluded by the stated numerical condition.

These transparent propositions have no inhabitant, axiom or new mathematical
result in their body. They assert only the general actual classical-group
properties; no staircase, character, pair, field, generation or source-case
conclusion is included. Focused primary and independent pre-use review and
root registration are required before any consumer uses these inputs. -/

noncomputable section
namespace Feit.FiniteClassicalQuasisimplicityInputR6

/-- Actual finite SL in matrix dimension at least three is perfect, and its
quotient by its whole center is simple (including nontriviality). -/
def LinearQuasisimplicityInput : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 3≤n →
    Group.IsPerfect (Matrix.SpecialLinearGroup (Fin n) F) ∧
      IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))

/-- Actual finite SU over a quadratic finite-field extension is perfect and
has simple whole-center quotient in dimension at least three, excluding
the sole relevant soluble exception SU_3(2). -/
def UnitaryQuasisimplicityInput : Prop :=
  ∀ (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ), 3≤n → (n=3 → 2<Nat.card F) →
    Group.IsPerfect (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) ∧
      IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)

end Feit.FiniteClassicalQuasisimplicityInputR6
