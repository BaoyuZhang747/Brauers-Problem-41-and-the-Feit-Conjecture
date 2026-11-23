import Feit.SpecialLinearConjugateLangContextR9

/-! Apply the generic comparison to a constructed opaque context, then transport
the entire Result along the retained context equality. No original geometry
carrier conversion is performed here. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangContextComparisonR9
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
open HomogeneousLangComparisonContextR9
set_option profiler true
set_option profiler.threshold 500
set_option diagnostics true
set_option diagnostics.threshold 500

opaque sealedComparison : Result L (SpecialLinearConjugateLangContextR9.sealedInput (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC) (hQuotient := hQuotient)).val :=
  HomogeneousLangComparisonContextR9.comparison L (SpecialLinearConjugateLangContextR9.sealedInput (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC) (hQuotient := hQuotient)).val

opaque comparison : Result L (SpecialLinearConjugateLangContextR9.inputValue (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC) (hQuotient := hQuotient)) :=
  Eq.mp (congrArg (Result L) (SpecialLinearConjugateLangContextR9.sealedInput (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC) (hQuotient := hQuotient)).property)
    (sealedComparison (F := F) (L := L) (I := I) (ell := ell) (r := r) (hq := hq) (e := e) (p := p) (b := b) (w := w) (C := C) (hC := hC) (hQuotient := hQuotient))

end Feit.SpecialLinearConjugateLangContextComparisonR9
