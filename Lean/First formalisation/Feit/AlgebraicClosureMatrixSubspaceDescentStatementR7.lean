import Feit.FiniteFieldFixedMatricesR3

/-! UNAPPROVED DEFINITION-ONLY PROPOSAL, outside the proof tree.
Algebraic-closure specialization of Milne A.64, printed page 584.
The natural coefficient Galois action is continuous because each actual
matrix has finitely many algebraic entries. No inhabitant or consumer.
The earlier finite-extension proposal is preserved unchanged.
-/

noncomputable section
namespace Feit.AlgebraicClosureMatrixSubspaceDescentStatementR7

def coefficientFrobenius (F L I : Type*) [Field F] [Field L]
    (A : Matrix I I L) : Matrix I I L :=
  A.map (fun x => x ^ Nat.card F)

def rationalMatrices (F L I : Type*) [Field F] [Field L] [Algebra F L]
    (W : Submodule L (Matrix I I L)) : Set (Matrix I I L) :=
  { A | A ∈ W ∧ ∃ B : Matrix I I F, A = B.map (algebraMap F L) }

/-- Proposed OLD universal semilinear descent over the actual algebraic closure.
No subgroup, Levi predicate, selected rational model or source label is supplied.
Only literal coefficient q-stability of the actual matrix subspace is assumed. -/
def Statement (F L I : Type*) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] : Prop :=
  ∀ W : Submodule L (Matrix I I L),
    (∀ A : Matrix I I L, coefficientFrobenius F L I A ∈ W ↔ A ∈ W) →
    Submodule.span L (rationalMatrices F L I W) = W

end Feit.AlgebraicClosureMatrixSubspaceDescentStatementR7
