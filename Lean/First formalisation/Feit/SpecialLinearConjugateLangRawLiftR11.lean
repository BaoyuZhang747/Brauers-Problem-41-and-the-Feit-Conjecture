import Feit.SpecialLinearConjugateLangRawPointQuotientR11
import Feit.CategoryPointLiftSquareR11

/-! Body-inferred join of the checked point-composed quotient law, the
existing actual quotient-isomorphism point square, and the original lift
hypothesis. No literal expected output type is supplied. This proof-valued
definition requires DIRECT and complete actual-type/SAME-witness audit. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangRawLiftR11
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
local notation "v" => targetWeight I w b p
local notation "i" => SpecialLinearStrictAlgebraicR8.inclusion L I w
local notation "j" => SpecialLinearStrictAlgebraicR8.inclusion L I v
local notation "hi" => SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion L I w
local notation "hj" => SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion L I v
local notation "hft" => ambient_locallyOfFiniteType L I
local notation "hqc" => ambient_quasiCompact L I
local notation "haff" => ambient_isAffine L I
local notation "Q" => SpecialLinearStrictQuotientR8.quotientData L I w hQuotient
local notation "R" => SpecialLinearStrictQuotientR8.quotientData L I v hQuotient
local notation "O" => canonicalOrbit L i j hi hj hft hqc haff hQuotient Q R
local notation "phi" => SpecialLinearPolynomialSchemeR8.word L I ell r b p
local notation "u" => SpecialLinearStrictPolynomialSchemeR8.word L I ell w r b p
local notation "hu" => SpecialLinearStrictPolynomialSchemeR8.inclusion_square L I ell w r b p

def raw_on_lift (T : Over (Spec (CommRingCat.of L)))
    (y : T ⟶ (SpecialLinearLangGeometryR8.geometry L I ell w r b p i₀ hQuotient hOrbit).obj)
    (g : T ⟶ (ambientGroup L I).X)
    (hy : y ≫ HomogeneousLangFiberR8.toQuotient L Q R phi u hu O=g ≫ (Q).quotientMap) :=
  CategoryPointLiftSquareR11.lift_square_of_point
    (SpecialLinearConjugateLangRawPointQuotientR11.raw_quotient_after_point
      F L I ell r hq e p b w C hC i₀ hQuotient hOrbit T y)
    (SpecialLinearConjugateStrictQuotientR8.quotientIso_point L I w C hQuotient T g)
    hy

end Feit.SpecialLinearConjugateLangRawLiftR11
