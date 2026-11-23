import Feit.ClassicalBlockDLEquivarianceInterfaceR7

/-! UNAPPROVED DEFINITION-ONLY PROPOSAL. No inhabitant and no consumer.

The OLD ambient rational-series covariance of Ruhstorfer Section2.9,
with the same type-A root-data convention as the registered block sibling.
All actual upper matrix/PGL groups, the SAME BlockDatum D and SAME fixed
published toral columns are retained. A word need not preserve a Levi
before its upper parameter conjugacy has been proved. This avoids any
unproved change-of-BlockDatum equality of published series.

The primal word is arbitrary-inner times permutation times optional graph
times p-power Frobenius. The dual word uses the INVERSE permutation;
inner factors on either side are arbitrary actual invertible matrices.
Both full matrix words commute with their indicated Frobenius and their
actual restrictions are pinned on every rational point/projective lift.
There are no block-membership, equal-weight-fiber, lower-group action,
selected chi/s, scalar-multiplicity, or desired Feit-conclusion premises.
Only upper ambient covariance is asserted by the proposed old statement.
It supplies neither lower covariance nor a correction preserving a Levi.
-/
noncomputable section
namespace Feit.ClassicalAmbientDLEquivarianceInterfaceR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

structure PairedAmbientAction (p : ℕ) (D : BlockDatum F L) where
  exponent : ℕ
  coefficient : L ≃+* L
  powerEquation : ∀x : L,coefficient x=x^(p^exponent)
  permutation : Equiv.Perm (Fin D.n)
  graph : Bool
  primalInner : MatrixGL L D.n
  dualInner : MatrixGL L D.n
  primal_commutes : Commute (matrixWord F L D primalInner permutation graph coefficient)
    (matrixFrobenius F L D.n D.permutation D.graph)
  dual_commutes : Commute (matrixWord F L D dualInner permutation.symm graph coefficient)
    (matrixFrobenius F L D.n D.permutation.symm D.graph)
  primalAction : MulAut (rationalGroup F L D false)
  primal_square : ∀g : rationalGroup F L D false,
    (primalAction g).val=matrixWord F L D primalInner permutation graph coefficient g.val
  dualAction : MulAut (rationalDual F L D false)
  dual_square : ∀(g : rationalDual F L D false)(x : MatrixGL L D.n),
    ProjGenLinGroup.mk x=g.val →
      (dualAction g).val=ProjGenLinGroup.mk
        (matrixWord F L D dualInner permutation.symm graph coefficient x)

variable {F L} (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)

/-- Proposed OLD universal ambient covariance; definition only pending
complete source/strict review and root pre-use registration. -/
def AmbientSeriesEquivarianceInput : Prop :=
  ∀(D : BlockDatum F L)(A : PairedAmbientAction F L p D)
    (s : rationalDual F L D false),semisimple F L D s.val →
    ∀chi : Irr (rationalGroup F L D false),
      chi∈series p psi U D false s ↔
        Irr.automorphism A.primalAction chi∈series p psi U D false (A.dualAction.symm s)

end Feit.ClassicalAmbientDLEquivarianceInterfaceR8
