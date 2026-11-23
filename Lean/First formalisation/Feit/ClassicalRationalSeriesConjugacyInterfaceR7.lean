import Feit.ClassicalBlockRationalDLInterfaceR7

/-!
UNAPPROVED DEFINITION-ONLY DRAFT. No inhabitant or consumer.

Geck--Malle Theorem 2.6.2 (printed167-168) explicitly states equality of
rational series for rationally conjugate semisimple parameters. Its proof
transports the actual dual torus by the SAME rational conjugator, then
uses equality of the corresponding toral DL columns.

This is a separate additive clause: the registered core's coverage and
nonempty-intersection criterion alone do not logically imply equality of
two arbitrary indexed subsets. The fixed published toral series remains
the core definition, not an arbitrary caller-selected relation.

Permitted source interpretation retains the actual algebraic closure of
finite F, prime characteristic p, and fixed published U with SAME psi.
-/

noncomputable section
namespace Feit.ClassicalRationalSeriesConjugacyInterfaceR7
open ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)

/-- GM2.6.2, literal rational-conjugacy invariance of the actual toral series. -/
def RationalSeriesConjugacyInput : Prop :=
  ∀ (D : BlockDatum F L) (lower : Bool) (s t : rationalDual F L D lower),
    semisimple F L D s.val → semisimple F L D t.val →
    (∃ x : rationalDual F L D lower, x*s*x⁻¹=t) →
      series p psi U D lower s = series p psi U D lower t

end Feit.ClassicalRationalSeriesConjugacyInterfaceR7
