import Feit.ClassicalBlockLangActionR8
import Feit.FiniteBimoduleContractionR8
import Feit.ImportedAlgebraicGeometryIdealSheafSubschemeR6

/-! DESIGN ONLY: not installed, submitted, approved or consumed.

BDR section2.E equation(2.1), specialized to the SAME independently
constructed canonical SL Lang scheme and its actual N times M action.
C and U mean ONE fixed pair of published constructions, not arbitrary
records satisfying unrelated axioms. The registered canonical-reference
interpretation fixes U.induction to this ordered parabolic convention.

The exact schematic-image equation, positive actual Frobenius iterate and
reducedness of the literal pullback are structural hypotheses. They are
separately constructed, never replaced by pointwise bijections. The old
clause supplies only the universal ordinary cohomological definition of R.
No selected chi/beta, signed multiplicity, skew comparison or Feit conclusion
is supplied.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReferenceDLCompactSupportInterfaceR8
open ClassicalBlockRationalDLInterfaceR7 ClassicalCompactSupportInterfaceR8

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (C : PublishedCompactSupport L p)

/-- OLD universal ordinary bimodule contraction for the actual reference
Lang variety. Source-domain guards are inside the proposition. -/
def ReferenceInductionInput : Prop :=
  ∀ (_hclosed : IsAlgClosed L) (_hprime : p.Prime) (_hchar : CharP L p)
    (D : BlockDatum F L) (f : ℕ) (_hf : 0 < f)
    (hq : Nat.card F = p^f)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement L),
  ((SpecialLinearStrictAlgebraicR8.inclusion L (Fin D.n) D.weight ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin D.n) p f D.graph D.permutation).hom.hom.left).ker =
    (SpecialLinearStrictAlgebraicR8.inclusion L (Fin D.n)
      (SpecialLinearStrictPolynomialR8.targetWeight (Fin D.n) D.weight
        D.graph D.permutation)).hom.hom.left.ker →
  ∀ (m t : ℕ), 0 < m → 0 < t →
    (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin D.n) p f D.graph D.permutation)) ^ m =
      End.of (SpecialLinearPolynomialSchemeR8.power L (Fin D.n) p t) →
  let X := ClassicalBlockLangActionR8.geometry F L D p f hQuotient hOrbit
  IsReduced X.obj.left →
  ∀ (ell : CoefficientPrime p) (beta : Irr (rationalGroup F L D true))
    (n : rationalGroup F L D false),
    FiniteBimoduleContractionR8.contract
      (eulerTrace C X ell
        (ClassicalBlockLangActionR8.action F L D p f hq hQuotient hOrbit))
      (beta : rationalGroup F L D true → ℂ) n =
        (U.induction D beta.closureValue n : ℂ)

end Feit.ReferenceDLCompactSupportInterfaceR8
