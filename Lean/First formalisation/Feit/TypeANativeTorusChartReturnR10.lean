import Feit.TypeAVaryingTorusTupleR10

/-! Iterate the actual native TorusPair equations. Uniform step and the
ordered graph array are structural descriptions of the concrete word;
the torus permutations remain arbitrary and both returns are GL-valued. -/
noncomputable section
namespace Feit.TypeANativeTorusChartReturnR10
open Matrix PairedCyclicProductToralDomainR9
open TypeAOrderedFrameReturnR10 TypeAReferenceTorusReturnR9
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) (T : TorusPair L p D lower)
  (k : ℕ) (b epsilon : Bool)
  (hstep : ∀j,D.step j=k) (hgraph : ∀j,D.graph j=arrowGraph r b epsilon j)
  (A : Type) [CommRing A] [Algebra L A]

include hstep hgraph in
theorem primal_square (u : Fin (r+1)→Fin n→Aˣ) :
    primalPolynomial L p D.toMatrixData A (conjugateDiagonal L A T.primalConjugator u)=
      conjugateDiagonal L A T.primalConjugator
        (TypeAVaryingTorusTupleR10.primal r T.permutation L p A k b epsilon u) := by
  rw [T.primal_equation]
  apply congrArg (conjugateDiagonal L A T.primalConjugator)
  funext j i
  change unitPower L p A (D.step (CycleFactorReversalR9.previous r j))
    (D.graph (CycleFactorReversalR9.previous r j))
    (u (CycleFactorReversalR9.previous r j)
      ((T.permutation (CycleFactorReversalR9.previous r j)).symm i)) =
    unitPower L p A k (arrowGraph r b epsilon (CycleFactorReversalR9.previous r j))
      (u (CycleFactorReversalR9.previous r j)
        ((T.permutation (CycleFactorReversalR9.previous r j)).symm i))
  rw [hstep,hgraph]

include hstep hgraph in
theorem dual_square (u : Fin (r+1)→Fin n→Aˣ) :
    dualPolynomial L p D.toMatrixData A (conjugateDiagonal L A T.dualConjugator u)=
      conjugateDiagonal L A T.dualConjugator
        (TypeAVaryingTorusTupleR10.dual r T.permutation L p A k b epsilon u) := by
  rw [T.dual_equation]
  apply congrArg (conjugateDiagonal L A T.dualConjugator)
  funext j i
  change unitPower L p A (D.step j) (D.graph j)
    (u (CycleFactorReversalR9.next r j) (T.permutation j i)) =
    unitPower L p A k (arrowGraph r b epsilon j)
      (u (CycleFactorReversalR9.next r j) (T.permutation j i))
  rw [hstep,hgraph]

include hstep hgraph in
theorem primal_iterate (m : ℕ) (u : Fin (r+1)→Fin n→Aˣ) :
    (primalPolynomial L p D.toMatrixData A)^[m] (conjugateDiagonal L A T.primalConjugator u)=
      conjugateDiagonal L A T.primalConjugator
        ((TypeAVaryingTorusTupleR10.primal r T.permutation L p A k b epsilon)^[m] u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,primal_square L p D lower T k b epsilon hstep hgraph,
      Function.iterate_succ_apply']

include hstep hgraph in
theorem dual_iterate (m : ℕ) (u : Fin (r+1)→Fin n→Aˣ) :
    (dualPolynomial L p D.toMatrixData A)^[m] (conjugateDiagonal L A T.dualConjugator u)=
      conjugateDiagonal L A T.dualConjugator
        ((TypeAVaryingTorusTupleR10.dual r T.permutation L p A k b epsilon)^[m] u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,dual_square L p D lower T k b epsilon hstep hgraph,
      Function.iterate_succ_apply']

include hstep hgraph in
theorem primal_zero_return (u : Fin (r+1)→Fin n→Aˣ) :
    (primalPolynomial L p D.toMatrixData A)^[r+1]
        (conjugateDiagonal L A T.primalConjugator u) 0=
      baseChange L A (T.primalConjugator 0)*
        ClassicalConcreteTorusBaseChangeR8.diagonalUnit A (Fin n)
          (tupleAction (Fin n) Aˣ
            (TypeAVaryingTorusReturnR10.permutationPrefix (TypeAVaryingTorusTupleR10.extend r T.permutation) (r+1))
            (SignedPrimeTorusDenominatorR8.signedPrimePower p (k*(r+1)) epsilon) (u 0))*
        (baseChange L A (T.primalConjugator 0))⁻¹ := by
  rw [primal_iterate L p D lower T k b epsilon hstep hgraph]
  change _*(ClassicalConcreteTorusBaseChangeR8.diagonalUnit A (Fin n) _)*_=_
  rw [TypeAVaryingTorusTupleR10.primal_return]

include hstep hgraph in
theorem dual_zero_return (u : Fin (r+1)→Fin n→Aˣ) :
    (dualPolynomial L p D.toMatrixData A)^[r+1]
        (conjugateDiagonal L A T.dualConjugator u) 0=
      baseChange L A (T.dualConjugator 0)*
        ClassicalConcreteTorusBaseChangeR8.diagonalUnit A (Fin n)
          (tupleAction (Fin n) Aˣ
            (TypeAVaryingTorusReturnR10.permutationPrefix (TypeAVaryingTorusTupleR10.extend r T.permutation) (r+1)).symm
            (SignedPrimeTorusDenominatorR8.signedPrimePower p (k*(r+1)) epsilon) (u 0))*
        (baseChange L A (T.dualConjugator 0))⁻¹ := by
  rw [dual_iterate L p D lower T k b epsilon hstep hgraph]
  change _*(ClassicalConcreteTorusBaseChangeR8.diagonalUnit A (Fin n) _)*_=_
  rw [TypeAVaryingTorusTupleR10.dual_return]

end Feit.TypeANativeTorusChartReturnR10
