import Feit.ReferenceDLCompactSupportInterfaceR8
import Feit.ClassicalBlockLangReducednessR8

/-! Actual canonical reference-induction contraction, conditional only on
the exact registered published reference clause and the old quotient/orbit/
reducedness inputs. The source field/cardinality data derive the positive
Frobenius exponent. The actual schematic image, positive scheme-word iterate
and reducedness of the SAME quotient-orbit Lang pullback are proved here.

C and U retain their fixed published interpretation and the SAME psi.
Every lower irreducible and upper group element is quantified. The actual
inverse-right action uses beta(m), with no selected sign or multiplicity.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Feit.ClassicalBlockReferenceInductionR8
open ClassicalBlockRationalDLInterfaceR7 ClassicalCompactSupportInterfaceR8

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi) (C : PublishedCompactSupport L p)
  (hReference : ReferenceDLCompactSupportInterfaceR8.ReferenceInductionInput F L p psi U C)
  (D : BlockDatum F L) (f : ℕ) (hq : Nat.card F=p^f)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
  (hCE : ConcreteSpecialLinearLangInputR8.Statement F L (Fin D.n))

include hReference hCE

theorem contract_eq_induction (ell : CoefficientPrime p)
    (beta : Irr (rationalGroup F L D true)) (n : rationalGroup F L D false) :
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (ClassicalBlockLangActionR8.geometry F L D p f hQuotient hOrbit) ell
        (ClassicalBlockLangActionR8.action F L D p f hq hQuotient hOrbit))
      (beta : rationalGroup F L D true → ℂ) n =
        (U.induction D beta.closureValue n : ℂ) := by
  have hf := ClassicalBlockLangReducednessR8.frobeniusExponent_pos F p f hq
  obtain ⟨m, hm, ht, hperiod⟩ := SpecialLinearPolynomialPeriodR8.exists_positive_power
    L (Fin D.n) p f hf D.graph D.permutation
  have himage := SpecialLinearStrictSchematicImageR8.ambient_kernel_eq
    L (Fin D.n) p D.weight f D.graph D.permutation
  have hred : IsReduced
      (ClassicalBlockLangActionR8.geometry F L D p f hQuotient hOrbit).obj.left :=
    ClassicalBlockLangReducednessR8.isReduced F L D p f hq hQuotient hOrbit hCE
  exact hReference (inferInstance : IsAlgClosed L) (Fact.out : p.Prime)
    (inferInstance : CharP L p) D f hf hq hQuotient hOrbit himage
    m (f*m) hm ht hperiod hred ell beta n

theorem contraction_function (ell : CoefficientPrime p)
    (beta : Irr (rationalGroup F L D true)) :
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (ClassicalBlockLangActionR8.geometry F L D p f hQuotient hOrbit) ell
        (ClassicalBlockLangActionR8.action F L D p f hq hQuotient hOrbit))
      (beta : rationalGroup F L D true → ℂ) =
        fun n => (U.induction D beta.closureValue n : ℂ) := by
  funext n
  exact contract_eq_induction F L p psi U C hReference D f hq hQuotient hOrbit hCE ell beta n

end Feit.ClassicalBlockReferenceInductionR8
