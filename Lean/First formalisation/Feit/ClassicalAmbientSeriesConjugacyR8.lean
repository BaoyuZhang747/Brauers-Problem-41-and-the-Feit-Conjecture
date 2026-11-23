import Feit.ClassicalAmbientDLEquivarianceInterfaceR8
import Feit.ClassicalMatrixWordSemisimpleR8

/-! SAME-D rational series intersection yields actual rational dual conjugacy.
The transformed parameter's semisimplicity is proved, not assumed.
Old inputs are used only in the exact registered finite-field/geometric scope. -/
noncomputable section
namespace Feit.ClassicalAmbientSeriesConjugacyR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalAmbientDLEquivarianceInterfaceR8 ClassicalMatrixWordSemisimpleR8

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) (D : BlockDatum F L) (A : PairedAmbientAction F L p D)

theorem forward_semisimple (s : rationalDual F L D false)
    (hs : semisimple F L D s.val) : semisimple F L D (A.dualAction s).val :=
  word_semisimple F L D A.dualInner A.permutation.symm A.graph A.coefficient
    s.val (A.dualAction s).val (A.dual_square s) hs

theorem inverse_semisimple (s : rationalDual F L D false)
    (hs : semisimple F L D s.val) : semisimple F L D (A.dualAction.symm s).val :=
  inverse_preserves A.dualAction.toEquiv (fun x => semisimple F L D x.val)
    (forward_semisimple F L p D A) s hs

variable [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hAmbient : AmbientSeriesEquivarianceInput p psi U)

include hp hchar hPartition hAmbient in
theorem inverse_parameter_conjugate (s : rationalDual F L D false)
    (hs : semisimple F L D s.val) (chi : Irr (rationalGroup F L D false))
    (hchi : chi∈series p psi U D false s)
    (hmoved : Irr.automorphism A.primalAction chi∈series p psi U D false s) :
    ∃x : rationalDual F L D false,x*s*x⁻¹=A.dualAction.symm s := by
  have ht := (hAmbient D A s hs chi).mp hchi
  exact ((hPartition D false).2 s (A.dualAction.symm s) hs
    (inverse_semisimple F L p D A s hs)).mp ⟨Irr.automorphism A.primalAction chi,hmoved,ht⟩

end Feit.ClassicalAmbientSeriesConjugacyR8
