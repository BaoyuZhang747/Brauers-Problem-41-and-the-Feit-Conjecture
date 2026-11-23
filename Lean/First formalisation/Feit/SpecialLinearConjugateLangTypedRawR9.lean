import Feit.SpecialLinearConjugateLangInputsR9
import Feit.SpecialLinearConjugateLangGeometryR8
import Feit.SpecialLinearConjugateStrictQuotientR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8
import Feit.SpecialLinearLangGeometryR8
import Feit.HomogeneousConjugateLangR8

/-! The actual Cp-conjugate Lang variety of the source ordered SL radical.
Its two subgroup inclusions are the source U and its Frobenius image, both
followed by the SAME inner(C). The ambient word is the target Frobenius.
The full scheme isomorphism and both quotient/orbit projections are derived;
no target-weight Levi identification or induction comparison is supplied. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangTypedRawR9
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

/-- Only the exact raw specialization is tested here. The literal inferred
subtype retains the typed words and proof adapters; original geometry transport
is deliberately a later declaration after this application checks. -/
def comparison :=
  HomogeneousLangExplicitComparisonR9.comparison L
    (G := ambientGroup L I) (G' := ambientGroup L I)
    (H := strictGroup L I w) (J := strictGroup L I v)
    i j (SpecialLinearConjugateLangInputsR9.ambientIso L I C) ic jc
    (SpecialLinearConjugateLangInputsR9.sourceInclusion_eq L I w C)
    (SpecialLinearConjugateLangInputsR9.targetInclusion_eq (L := L) (I := I) (p := p) (b := b) (w := w) (C := C))
    Q R Qc Rc W Wc O Oc hO hOc
    (SpecialLinearConjugateLangInputsR9.sourceWord (L := L) (I := I) (ell := ell) (r := r) (p := p) (b := b))
    (SpecialLinearConjugateLangInputsR9.targetWord (L := L) (I := I) (ell := ell) (r := r) (e := e) (b := b))
    (SpecialLinearConjugateLangInputsR9.subgroupWord (L := L) (I := I) (ell := ell) (r := r) (p := p) (b := b) (w := w))
    (SpecialLinearConjugateLangInputsR9.sourceSquare (L := L) (I := I) (ell := ell) (r := r) (p := p) (b := b) (w := w))
    (SpecialLinearConjugateLangInputsR9.conjugateSquare (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC))
    (SpecialLinearConjugateLangInputsR9.frobeniusSquare (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (C := C) (hC := hC))
    (SpecialLinearConjugateLangInputsR9.quotientComparison L I w C hQuotient)

end Feit.SpecialLinearConjugateLangTypedRawR9
