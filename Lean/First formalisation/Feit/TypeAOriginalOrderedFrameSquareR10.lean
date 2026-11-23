import Feit.TypeAOriginalFramePolynomialSquareR10
import Feit.TypeAOrderedFrameReturnR10

/-! WORK ONLY. The SAME original internal and wrap equations yield the full
ordered product square with the constant original conjugator C0. The frames
are normalized by H(0)=1. Neither a product square nor a commuting permutation
condition is an additional hypothesis. -/
noncomputable section
namespace Feit.TypeAOriginalOrderedFrameSquareR10
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open TypeAPrimeGraphWrapChartsR9 TypeAOrderedFrameReturnR10 CycleFactorReversalR9
open TypeATorusForwardConjugationR8 TypeAFramePolynomialConjugationR9

variable (r : ℕ) (I L : Type) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b epsilon : Bool)
  (v E : Equiv.Perm I) (C0 Y Ywrap : GeneralLinearGroup I L)
  (H : ℕ → GeneralLinearGroup I L) (hH0 : H 0=1)
  (hstep : ∀j, Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C0*H j)=
    C0*H (j+1)*permutationUnit L v)
  (hwrap : C0⁻¹*Ywrap*matrixAction L (iterateFrobeniusEquiv L p k)
    (wrapGraph (r+1) b epsilon) (C0*H r)=permutationUnit L (E*(v^r)⁻¹))

def targetInner : Fin (r+1) → GeneralLinearGroup I L :=
  Fin.cases Ywrap (fun _=>Y)

include hH0 hstep hwrap in
theorem adjacent (j : Fin (r+1)) :
    targetInner r I L Y Ywrap j*
      matrixAction L (iterateFrobeniusEquiv L p k)
        (arrowGraph r b epsilon (previous r j)) (C0*H (previous r j).val)=
      C0*H j.val*permutationUnit L (arrowPermutation r v E (previous r j)) := by
  cases j using Fin.cases with
  | zero =>
    have hw : Ywrap*matrixAction L (iterateFrobeniusEquiv L p k)
        (wrapGraph (r+1) b epsilon) (C0*H r)=C0*permutationUnit L (E*(v^r)⁻¹) := by
      calc
        _=C0*(C0⁻¹*Ywrap*matrixAction L (iterateFrobeniusEquiv L p k)
          (wrapGraph (r+1) b epsilon) (C0*H r)) := by group
        _=_ := by rw [hwrap]
    simpa [targetInner,previous_zero,arrowGraph,arrowPermutation,hH0] using hw
  | succ i =>
    simpa [targetInner,previous_succ,arrowGraph,arrowPermutation] using hstep i.val

include hH0 hstep hwrap in
theorem product_square (A : Type) [CommRing A] [Algebra L A]
    (g : Fin (r+1) → GeneralLinearGroup I A) :
    (fun j=>GeneralLinearGroup.map (algebraMap L A) (targetInner r I L Y Ywrap j)*
      matrixWord L I p k (arrowGraph r b epsilon (previous r j)) 1 A
        (GeneralLinearGroup.map (algebraMap L A) C0*g (previous r j)*
          (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) (targetInner r I L Y Ywrap j))⁻¹)=
    (fun j=>GeneralLinearGroup.map (algebraMap L A) C0*
      polynomial (Fin (r+1)) I L p (fun _=>k)
        (fun j=>arrowGraph r b epsilon (previous r j))
        (fun j=>arrowPermutation r v E (previous r j)) (previous r) (fun j=>H j.val) A g j*
      (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹) :=
  TypeAOriginalFramePolynomialSquareR10.product_square I L p (Fin (r+1))
    (fun _=>k) (fun j=>arrowGraph r b epsilon (previous r j))
    (fun j=>arrowPermutation r v E (previous r j)) (previous r)
    C0 (targetInner r I L Y Ywrap) (fun j=>H j.val)
    (adjacent r I L p k b epsilon v E C0 Y Ywrap H hH0 hstep hwrap) A g

end Feit.TypeAOriginalOrderedFrameSquareR10
