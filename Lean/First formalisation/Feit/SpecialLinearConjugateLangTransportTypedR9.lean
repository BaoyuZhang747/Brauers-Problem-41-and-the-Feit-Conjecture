import Feit.TwoProjectionResultEqualityR10
import Feit.SpecialLinearConjugateLangTransportInferredR9
import Feit.SpecialLinearConjugateLangResultTypeR9
import Feit.HomogeneousLangExplicitComparisonIdentityR9
import Feit.SpecialLinearConjugateLangContextComparisonR9
import Feit.SpecialLinearConjugateLangContextWitnessesR9
import Feit.TwoProjectionTransportR9
import Feit.SpecialLinearConjugateLangGeometryR8
import Feit.SpecialLinearConjugateStrictQuotientR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8
import Feit.SpecialLinearLangGeometryR8
import Feit.HomogeneousConjugateLangR8

/-! Bounded conversion diagnostic only. This module preserves the original
inputs and resource options; no manuscript result or consumer release is claimed. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangTransportTypedR9
open Feit.SpecialLinearConjugateLangR8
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

set_option profiler true
set_option profiler.threshold 500
set_option diagnostics true
set_option diagnostics.threshold 500

opaque comparison :
    { E : (SpecialLinearLangGeometryR8.geometry L I ell w r b p i₀ hQuotient hOrbit).obj ≅
        (geometry F L I ell r hq e p b w C hC i₀ hQuotient hOrbit).obj //
      E.hom ≫ quotientProjection F L I ell r hq e p b w C hC i₀ hQuotient hOrbit=
        HomogeneousLangFiberR8.toQuotient L Q R phi u hu O ≫
          (SpecialLinearConjugateStrictQuotientR8.quotientIso L I w C hQuotient).hom ∧
      E.hom ≫ orbitProjection F L I ell r hq e p b w C hC i₀ hQuotient hOrbit=
        HomogeneousLangFiberR8.toOrbit L Q R phi u hu O ≫
          (HomogeneousConjugateLangR8.intersectionIso L i j a W Wc).hom } :=
  Eq.mp
    (TwoProjectionResultEqualityR10.result_eq
      (SpecialLinearLangGeometryR8.geometry L I ell w r b p i₀ hQuotient hOrbit).obj
      (geometry F L I ell r hq e p b w C hC i₀ hQuotient hOrbit).obj
      (Q).quotient (Qc).quotient (W).quotient (Wc).quotient
      (HomogeneousLangFiberR8.toQuotient L Q R phi u hu O)
      (quotientProjection F L I ell r hq e p b w C hC i₀ hQuotient hOrbit)
      (HomogeneousLangFiberR8.toOrbit L Q R phi u hu O)
      (orbitProjection F L I ell r hq e p b w C hC i₀ hQuotient hOrbit)
      (SpecialLinearConjugateStrictQuotientR8.quotientIso L I w C hQuotient)
      (HomogeneousConjugateLangR8.intersectionIso L i j a W Wc))
    (SpecialLinearConjugateLangTransportInferredR9.comparison (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC) (hQuotient := hQuotient) (i₀ := i₀) (hOrbit := hOrbit))

end Feit.SpecialLinearConjugateLangTransportTypedR9
