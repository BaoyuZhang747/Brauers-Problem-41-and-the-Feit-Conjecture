import Feit.SpecialLinearConjugateLangRawQuotientR11

/-! Left composition of the audited actual quotient law at one original
source-geometry point. Its equality is inferred from congrArg; there is no
lift hypothesis, quotient-square composition or literal output annotation.
This proof-valued definition requires DIRECT and complete actual-type audit. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangRawPointQuotientR11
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


def raw_quotient_after_point (T : Over (Spec (CommRingCat.of L)))
    (y : T ⟶ (SpecialLinearLangGeometryR8.geometry L I ell w r b p i₀ hQuotient hOrbit).obj) :=
  congrArg (fun f => y ≫ f)
    (SpecialLinearConjugateLangRawQuotientR11.raw_quotient
      F L I ell r hq e p b w C hC i₀ hQuotient hOrbit)

end Feit.SpecialLinearConjugateLangRawPointQuotientR11
