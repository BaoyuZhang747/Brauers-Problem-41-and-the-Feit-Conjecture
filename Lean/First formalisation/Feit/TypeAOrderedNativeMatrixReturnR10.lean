import Feit.TypeANormalizedPairedMatrixR10
import Feit.TypeAOrderedFrameReturnR10

/-! The actual normalized MatrixData has both literal full GL returns.
This is an all-algebra calculation, including the genuine opposite GL
word before quotienting. No supplied return or point recognition occurs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedNativeMatrixReturnR10
open Matrix PairedCyclicProductToralDomainR9 TypeANormalizedPairedMatrixR10
open TypeAOrderedFrameReturnR10 TypeATorusForwardConjugationR8
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (r n : ℕ) (hn : 0<n) (k : ℕ) (hk : 0<k) (b epsilon : Bool)
  (v E : Equiv.Perm (Fin n)) (H : Index r→GeneralLinearGroup (Fin n) L)
  (w : Fin n→ℤ) (A : Type) [CommRing A] [Algebra L A]

theorem primal_return (hzero : H 0=1) (g : Index r→GeneralLinearGroup (Fin n) A) :
    (primalPolynomial L p (matrixData L p r n hn k hk
      (arrowGraph r b epsilon) (arrowPermutation r v E) H w) A)^[r+1] g 0=
      matrixWord L (Fin n) p (k*(r+1)) epsilon E A (g 0) := by
  have he : primalPolynomial L p (matrixData L p r n hn k hk
      (arrowGraph r b epsilon) (arrowPermutation r v E) H w) A=
    TypeAFramePolynomialConjugationR9.polynomial (Index r) (Fin n) L p (fun _=>k)
      (fun j=>arrowGraph r b epsilon ((next r).symm j))
      (fun j=>arrowPermutation r v E ((next r).symm j)) (next r).symm H A :=
    funext (fun x=>primal_eq_framed L p r n hn k hk
      (arrowGraph r b epsilon) (arrowPermutation r v E) H w A x)
  rw [he]
  exact framed_primal_return r L (Fin n) p k b epsilon v E A H hzero g

theorem dual_return (g : Index r→GeneralLinearGroup (Fin n) A) :
    (dualPolynomial L p (matrixData L p r n hn k hk
      (arrowGraph r b epsilon) (arrowPermutation r v E) H w) A)^[r+1] g 0=
      matrixWord L (Fin n) p (k*(r+1)) epsilon E.symm A (g 0) := by
  have he : dualPolynomial L p (matrixData L p r n hn k hk
      (arrowGraph r b epsilon) (arrowPermutation r v E) H w) A=
    BareCyclicGLPolynomialPeriodR9.bare (Index r) (Fin n) L p k (next r)
      (arrowGraph r b epsilon) (fun j=>(arrowPermutation r v E j).symm) A :=
    funext (fun x=>dual_eq_bare L p r n hn k hk
      (arrowGraph r b epsilon) (arrowPermutation r v E) H w A x)
  rw [he]
  exact dual_polynomial_return r L (Fin n) p k b epsilon v E A g

end Feit.TypeAOrderedNativeMatrixReturnR10
