import Feit.HomogeneousLangExplicitComparisonIdentityR9
import Feit.SpecialLinearConjugateLangGeometryR8
import Feit.SpecialLinearConjugateStrictQuotientR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8
import Feit.SpecialLinearLangGeometryR8
import Feit.HomogeneousConjugateLangR8

/-! Typed input adapters for the exact concrete conjugate Lang comparison.
Each data adapter is transparent and retains its original value. Proof adapters
check one dependent boundary separately; no comparison or geometric input is assumed. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangInputsR9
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

set_option profiler true
set_option profiler.threshold 500
set_option diagnostics true
set_option diagnostics.threshold 500

def ambientIso : ambientGroup L I ≅ ambientGroup L I := a

def sourceWord : ambientGroup L I ⟶ ambientGroup L I := phi

def targetWord : ambientGroup L I ⟶ ambientGroup L I := phic

def subgroupWord : strictGroup L I w ⟶ strictGroup L I v := u

theorem sourceInclusion_eq :
    ic = i ≫ (ambientIso L I C).hom := rfl

theorem targetInclusion_eq :
    jc = j ≫ (ambientIso L I C).hom := rfl

theorem sourceSquare :
    i ≫ sourceWord (L := L) (I := I) (ell := ell) (r := r) (p := p) (b := b) = subgroupWord (L := L) (I := I) (ell := ell) (r := r) (p := p) (b := b) (w := w) ≫ j := hu

include hq hC in
theorem conjugateSquare :
    ic ≫ targetWord (L := L) (I := I) (ell := ell) (r := r) (e := e) (b := b) = subgroupWord (L := L) (I := I) (ell := ell) (r := r) (p := p) (b := b) (w := w) ≫ jc :=
  Feit.SpecialLinearConjugateLangR8.inclusion_square F L I ell r hq e p b w C hC

include hq hC in
theorem frobeniusSquare :
    (ambientIso L I C).hom ≫ targetWord (L := L) (I := I) (ell := ell) (r := r) (e := e) (b := b) =
      sourceWord (L := L) (I := I) (ell := ell) (r := r) (p := p) (b := b) ≫ (ambientIso L I C).hom := hF

def quotientComparison :
    { E : (Q).quotient ≅ (Qc).quotient //
      (Q).quotientMap ≫ E.hom = (ambientIso L I C).hom.hom.hom ≫ (Qc).quotientMap } :=
  SpecialLinearConjugateStrictQuotientR8.quotientComparison L I w C hQuotient

end Feit.SpecialLinearConjugateLangInputsR9
