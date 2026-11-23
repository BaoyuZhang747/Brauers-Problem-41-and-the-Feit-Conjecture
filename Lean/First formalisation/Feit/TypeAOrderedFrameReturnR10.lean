import Feit.TypeACyclicProjectiveReturnR10
import Feit.TypeAFramedCoordinateReturnR10
import Feit.CycleFactorReversalR9

/-! Concrete ordered internal/wrap arrays, with the actual frame correction.
Both matrix returns are derived; the normalized primal result assumes only
H(0)=1, not a return equation. No paired-domain or published input is used. -/
noncomputable section
namespace Feit.TypeAOrderedFrameReturnR10
open Matrix TypeATorusForwardConjugationR8 TypeAPrimeGraphWrapChartsR9
open CycleFactorReversalR9 TypeACyclicMatrixReturnR10

variable (n : ℕ)
def arrowGraph (b epsilon : Bool) : Fin (n+1)→Bool :=
  Fin.lastCases (wrapGraph (n+1) b epsilon) (fun _=>b)

def arrowPermutation {I : Type} (v E : Equiv.Perm I) : Fin (n+1)→Equiv.Perm I :=
  Fin.lastCases (E*(v^n)⁻¹) (fun _=>v)

variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (k : ℕ) (b epsilon : Bool) (v E : Equiv.Perm I)
  (A : Type) [CommRing A] [Algebra L A]

theorem primal_bare :
    (fun (g : Fin (n+1)→GeneralLinearGroup I A) j=>matrixWord L I p k
      (arrowGraph n b epsilon (previous n j)) (arrowPermutation n v E (previous n j)) A
        (g (previous n j)))=
      right n (matrixWord L I p k b v A)
        (matrixWord L I p k (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹) A) := by
  funext g j
  cases j using Fin.cases <;>
    simp [arrowGraph,arrowPermutation,TypeACyclicMatrixReturnR10.right]

theorem dual_bare :
    (fun (g : Fin (n+1)→GeneralLinearGroup I A) j=>matrixWord L I p k
      (arrowGraph n b epsilon j) (arrowPermutation n v E j).symm A (g (next n j)))=
      left n (matrixWord L I p k b v.symm A)
        (matrixWord L I p k (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹).symm A) := by
  funext g j
  cases j using Fin.lastCases <;>
    simp [arrowGraph,arrowPermutation,TypeACyclicMatrixReturnR10.left]

/-- The explicit normalized primal frame word has the original full return. -/
theorem framed_primal_return (H : Fin (n+1)→GeneralLinearGroup I L) (hH : H 0=1)
    (g : Fin (n+1)→GeneralLinearGroup I A) :
    ((TypeAFramePolynomialConjugationR9.polynomial (Fin (n+1)) I L p (fun _=>k)
      (fun j=>arrowGraph n b epsilon (previous n j))
      (fun j=>arrowPermutation n v E (previous n j)) (previous n) H A)^[n+1] g) 0=
        matrixWord L I p (k*(n+1)) epsilon E A (g 0) := by
  apply TypeAFramedCoordinateReturnR10.coordinate_return (Fin (n+1)) I L p (fun _=>k)
    (fun j=>arrowGraph n b epsilon (previous n j))
    (fun j=>arrowPermutation n v E (previous n j)) (previous n) H A 0 hH (n+1)
    (matrixWord L I p (k*(n+1)) epsilon E A) ?_ g
  intro x
  rw [primal_bare]
  exact primal_matrix_return n L I p A k b epsilon v E x

/-- The literal opposite bare matrix family returns with permutation E inverse. -/
theorem dual_polynomial_return (g : Fin (n+1)→GeneralLinearGroup I A) :
    ((fun (x : Fin (n+1)→GeneralLinearGroup I A) j=>matrixWord L I p k
      (arrowGraph n b epsilon j) (arrowPermutation n v E j).symm A (x (next n j)))^[n+1] g) 0=
      matrixWord L I p (k*(n+1)) epsilon E.symm A (g 0) := by
  rw [dual_bare]
  exact dual_matrix_return n L I p A k b epsilon v E g

variable [IsAlgClosed L]

/-- The same inverse-permutation return holds on every whole-center quotient point. -/
theorem dual_projective_return (g : Fin (n+1)→ProjGenLinGroup I L) :
    ((fun (x : Fin (n+1)→ProjGenLinGroup I L) j=>ProjectiveMatrixFrobeniusR7.action I L
      (arrowPermutation n v E j).symm (arrowGraph n b epsilon j)
        (iterateFrobeniusEquiv L p k) (x (next n j)))^[n+1] g) 0=
      ProjectiveMatrixFrobeniusR7.action I L E.symm epsilon
        (iterateFrobeniusEquiv L p (k*(n+1))) (g 0) := by
  have he : (fun (x : Fin (n+1)→ProjGenLinGroup I L) j=>ProjectiveMatrixFrobeniusR7.action I L
      (arrowPermutation n v E j).symm (arrowGraph n b epsilon j)
        (iterateFrobeniusEquiv L p k) (x (next n j)))=
    left n (ProjectiveMatrixFrobeniusR7.action I L v.symm b (iterateFrobeniusEquiv L p k))
      (ProjectiveMatrixFrobeniusR7.action I L (E*(v^n)⁻¹).symm (wrapGraph (n+1) b epsilon)
        (iterateFrobeniusEquiv L p k)) := by
    funext x j
    cases j using Fin.lastCases <;>
      simp [arrowGraph,arrowPermutation,TypeACyclicMatrixReturnR10.left]
  rw [he]
  exact TypeACyclicProjectiveReturnR10.dual_cyclic_return L I p k n b epsilon v E g

end Feit.TypeAOrderedFrameReturnR10
