import Feit.CategoryLiftSquareR10
import Feit.TwoProjectionResultAccessorsR10
import Feit.SpecialLinearConjugateLangTransportInferredR9
import Feit.HomogeneousLangExplicitComparisonIdentityR9
import Feit.SpecialLinearConjugateLangContextComparisonR9
import Feit.SpecialLinearConjugateLangContextWitnessesR9
import Feit.TwoProjectionTransportR9
import Feit.SpecialLinearConjugateLangGeometryR8
import Feit.SpecialLinearConjugateStrictQuotientR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8
import Feit.SpecialLinearLangGeometryR8
import Feit.HomogeneousConjugateLangR8

/-! WORK ONLY: body-inferred lift-square specialization for the exact original
Lang data. This isolates helper application from the original public result
annotation. The actual inferred type and witness must be read completely
before any original endpoint claim; the failed public module is unchanged. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangLiftRawR10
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
local notation "ic" => SpecialLinearConjugateStrictQuotientR8.inclusion L I w C
local notation "jc" => SpecialLinearConjugateStrictQuotientR8.inclusion L I v C
local notation "a" => SpecialLinearInnerSchemeR8.schemeIso L I C
local notation "hi" => SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion L I w
local notation "hj" => SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion L I v
local notation "hic" => SpecialLinearConjugateStrictQuotientR8.inclusion_isClosedImmersion L I w C
local notation "hjc" => SpecialLinearConjugateStrictQuotientR8.inclusion_isClosedImmersion L I v C
local notation "hft" => ambient_locallyOfFiniteType L I
local notation "hqc" => ambient_quasiCompact L I
local notation "haff" => ambient_isAffine L I
local notation "Q" => SpecialLinearStrictQuotientR8.quotientData L I w hQuotient
local notation "R" => SpecialLinearStrictQuotientR8.quotientData L I v hQuotient
local notation "Qc" => SpecialLinearConjugateStrictQuotientR8.quotientData L I w C hQuotient
local notation "Rc" => SpecialLinearConjugateStrictQuotientR8.quotientData L I v C hQuotient
local notation "W" => intersectionQuotient L i j hi hj hft hqc haff hQuotient
local notation "Wc" => intersectionQuotient L ic jc hic hjc hft hqc haff hQuotient
local notation "O" => canonicalOrbit L i j hi hj hft hqc haff hQuotient Q R
local notation "Oc" => canonicalOrbit L ic jc hic hjc hft hqc haff hQuotient Qc Rc
local notation "hO" => canonicalOrbit_square L i j hi hj hft hqc haff hQuotient Q R
local notation "hOc" => canonicalOrbit_square L ic jc hic hjc hft hqc haff hQuotient Qc Rc
local notation "phi" => SpecialLinearPolynomialSchemeR8.word L I ell r b p
local notation "phic" => SpecialLinearPolynomialSchemeR8.word L I ell r b e
local notation "u" => SpecialLinearStrictPolynomialSchemeR8.word L I ell w r b p
local notation "hu" => SpecialLinearStrictPolynomialSchemeR8.inclusion_square L I ell w r b p
local notation "hF" => SpecialLinearFrobeniusConjugacySchemeR8.scheme_square F L I ell r hq e p b C hC

local notation "D" => SpecialLinearConjugateLangContextR9.inputValue (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC) (hQuotient := hQuotient)

/-- The constructed comparison has the named two-projection Result type.
Its original geometry objects, four maps and two target isomorphisms are
retained from the checked transport; both projection equations remain fields.
This transparent definition avoids re-expanding their concrete hidden carriers
in a second literal-subtype annotation. -/
def schemeComparison :=
  SpecialLinearConjugateLangTransportInferredR9.comparison
    (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq)
    (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC)
    (i₀ := i₀) (hQuotient := hQuotient) (hOrbit := hOrbit)

def on_lift_raw (T : Over (Spec (CommRingCat.of L)))
    (y : T ⟶ (SpecialLinearLangGeometryR8.geometry L I ell w r b p i₀ hQuotient hOrbit).obj)
    (g : T ⟶ (ambientGroup L I).X)
    (hy : y ≫ HomogeneousLangFiberR8.toQuotient L Q R phi u hu O=g ≫ (Q).quotientMap) :=
  CategoryLiftSquareR10.lift_square
    (TwoProjectionResultAccessorsR10.quotient
      (schemeComparison F L I ell r hq e p b w C hC i₀ hQuotient hOrbit))
    (SpecialLinearConjugateStrictQuotientR8.quotientIso_square L I w C hQuotient)
    hy

end Feit.SpecialLinearConjugateLangLiftRawR10
