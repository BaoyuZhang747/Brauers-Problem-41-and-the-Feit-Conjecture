import Feit.ClassicalBlockStrictNormalizersR8
import Feit.SpecialLinearLangGeometryR8
import Feit.HomogeneousLangTranslationActionR8

/-! Actual original rational N times M acts on the SAME canonical Lang
scheme by n*x*m^-1. Rational points, both subgroup-normalization squares,
the full intersection action and Frobenius fixedness are all constructed.
Only the exact registered quotient/orbit inputs remain; no action or
normalizer premise is supplied. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClassicalBlockLangActionR8
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockBaseSchemePointsR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearStrictQuotientR8
open SpecialLinearStrictPolynomialR8 HomogeneousQuotientOrbitR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (D : BlockDatum F L)
variable (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "I" => Fin D.n
local notation "v" => targetWeight (Fin D.n) D.weight D.graph D.permutation
local notation "i" => inclusion L I D.weight
local notation "j" => inclusion L I v
local notation "Q" => quotientData L I D.weight hQuotient
local notation "R" => quotientData L I v hQuotient
local notation "hi" => inclusion_isClosedImmersion L I D.weight
local notation "hj" => inclusion_isClosedImmersion L I v
local notation "hft" => ambient_locallyOfFiniteType L I
local notation "hqc" => ambient_quasiCompact L I
local notation "haff" => ambient_isAffine L I
local notation "W" => intersectionQuotient L i j hi hj hft hqc haff hQuotient
local notation "O" => canonicalOrbit L i j hi hj hft hqc haff hQuotient Q R
local notation "hO" => canonicalOrbit_square L i j hi hj hft hqc haff hQuotient Q R
local notation "phi" => SpecialLinearPolynomialSchemeR8.word L I p f D.graph D.permutation
local notation "u" => SpecialLinearStrictPolynomialSchemeR8.word L I p D.weight f D.graph D.permutation
local notation "hu" => SpecialLinearStrictPolynomialSchemeR8.inclusion_square L I p D.weight f D.graph D.permutation
local notation "a" => rationalPoint F L D false
local notation "b" => rationalPoint F L D true
local notation "s" => ClassicalBlockStrictNormalizersR8.source F L D
local notation "t" => ClassicalBlockStrictNormalizersR8.target F L D
local notation "hs" => ClassicalBlockStrictNormalizersR8.source_normalizes F L D
local notation "ht" => ClassicalBlockStrictNormalizersR8.target_normalizes F L D
local notation "haF" => rationalPoint_fixed F L D p f hq false
local notation "hbF" => rationalPoint_fixed F L D p f hq true

def geometry : ClassicalCompactSupportInterfaceR8.Geometry L :=
  SpecialLinearLangGeometryR8.geometry L I p D.weight f D.graph D.permutation
    ⟨0,D.positive⟩ hQuotient hOrbit

def action : (rationalGroup F L D false × rationalGroup F L D true) →*
    CategoryTheory.Aut (geometry F L D p f hQuotient hOrbit).obj :=
  HomogeneousLangTranslationActionR8.action L i j Q R W O hO phi u hu
    a b s t hs ht haF hbF

def quotientProjection : (geometry F L D p f hQuotient hOrbit).obj ⟶ (Q).quotient :=
  HomogeneousLangFiberR8.toQuotient L Q R phi u hu O

theorem action_on_lift (n : rationalGroup F L D false) (m : rationalGroup F L D true)
    (T : Over (Spec (CommRingCat.of L)))
    (y : T ⟶ (geometry F L D p f hQuotient hOrbit).obj)
    (g : T ⟶ (ambientGroup L I).X)
    (hy : y ≫ quotientProjection F L D p f hQuotient hOrbit=g ≫ (Q).quotientMap) :
    (y ≫ (action F L D p f hq hQuotient hOrbit (n,m)).hom) ≫
      quotientProjection F L D p f hQuotient hOrbit =
    ((AlgebraicSchemeActionR8.baseMap L T ≫ rationalPoint F L D false n) * g *
      (AlgebraicSchemeActionR8.baseMap L T ≫ rationalPoint F L D true m)⁻¹) ≫ (Q).quotientMap :=
  HomogeneousLangTranslationActionR8.action_on_lift L i j Q R W O hO phi u hu
    a b s t hs ht haF hbF n m T y g hy
end Feit.ClassicalBlockLangActionR8
