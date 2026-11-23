import Feit.SpecialLinearConjugateLangProjectionR10
import Feit.TwoProjectionResultAccessorsR10

/-! The generic quotient-accessor law at the same constructed comparison.
Its proposition is inferred from the accessor application, without projecting
the concrete subtype predicate in a separate expected annotation. This proof-
valued definition requires direct proof and complete actual type audits. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangRawQuotientR11
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 SpecialLinearStrictAlgebraicR8
open SpecialLinearStrictPolynomialR8 HomogeneousQuotientOrbitR8

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (I : Type) [Fintype I] [DecidableEq I]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell] (r : ℕ)
  (hq : Nat.card F=ell^r) (e p : Equiv.Perm I) (b : Bool) (w : I → ℤ)
  (C : GeneralLinearGroup I L)
  (hC : permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) b C=C*permutationUnit L p)
  (i₀ : I) (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)

def raw_quotient :=
  TwoProjectionResultAccessorsR10.quotient
    (SpecialLinearConjugateLangProjectionR10.schemeComparison
      F L I ell r hq e p b w C hC i₀ hQuotient hOrbit)

end Feit.SpecialLinearConjugateLangRawQuotientR11
