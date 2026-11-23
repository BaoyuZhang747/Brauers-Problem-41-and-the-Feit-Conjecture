import Feit.PairedCyclicProductToralDomainR9
import Feit.TypeAFramePolynomialConjugationR9
import Feit.BareCyclicGLPolynomialPeriodR9

/-! WORK ONLY. The native domain's own strict/type gates must be released
before installing or submitting this consumer. This file identifies the
literal normalized primal and opposite dual matrix families. It supplies no
published input and asserts no recognition of an original source. -/
noncomputable section
open scoped Classical
namespace Feit.TypeANormalizedPairedMatrixR10
open Matrix PairedCyclicProductToralDomainR9

variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (r n : ℕ) (hn : 0<n) (k : ℕ) (hk : 0<k)
  (b : Index r → Bool) (e : Index r → Equiv.Perm (Fin n))
  (H : Index r → GeneralLinearGroup (Fin n) L) (w : Fin n → ℤ)

/-- The primal correction at arrow i uses target frame H(next i). -/
def matrixData : MatrixData L r n where
  positive_size := hn
  permutation := e
  graph := b
  step := fun _ => k
  positive_step := fun _ => hk
  primalInner i := TypeAFramePolynomialConjugationR9.inner
    (Index r) (Fin n) L p (fun _=>k)
    (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j))
    (next r).symm H (next r i)
  dualInner := fun _=>1
  weight := w

/-- All coefficients and arrows agree on every coefficient algebra. -/
theorem primal_eq_framed (A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A) :
    primalPolynomial L p (matrixData L p r n hn k hk b e H w) A g =
      TypeAFramePolynomialConjugationR9.polynomial
        (Index r) (Fin n) L p (fun _=>k)
        (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j))
        (next r).symm H A g := by
  funext j
  simp only [primalPolynomial, matrixData, baseChange,
    TypeAFramePolynomialConjugationR9.polynomial, Equiv.apply_symm_apply]

/-- The opposite target j uses source next(j) and inverse local permutation. -/
theorem dual_eq_bare (A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A) :
    dualPolynomial L p (matrixData L p r n hn k hk b e H w) A g =
      BareCyclicGLPolynomialPeriodR9.bare
        (Index r) (Fin n) L p k (next r) b (fun j=>(e j).symm) A g := by
  funext j
  simp only [dualPolynomial, matrixData, baseChange, map_one, one_mul,
    inv_one, mul_one, BareCyclicGLPolynomialPeriodR9.bare]

/-- Inverse permutations preserve the SAME equal-weight subset. -/
theorem inverse_fibres
    (he : ∀j i h, w (e j i)=w (e j h) ↔ w i=w h)
    (j : Index r) (i h : Fin n) :
    w ((e j).symm i)=w ((e j).symm h) ↔ w i=w h := by
  simpa only [Equiv.apply_symm_apply] using
    (he j ((e j).symm i) ((e j).symm h)).symm

end Feit.TypeANormalizedPairedMatrixR10
