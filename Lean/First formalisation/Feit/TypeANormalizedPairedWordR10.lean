import Feit.TypeANormalizedPairedMatrixR10
import Feit.TypeACorrectedWordPointsR9
import Feit.TypeAFramedWordLeviR9
import Feit.TypeAUniformWordFixedFiniteR9

/-! WORK ONLY. The native domain's own strict/type gates must be released
before installing or submitting this consumer. The literal point maps,
all-algebra Levi guards, positive powers and finite fixed groups are derived
for the SAME normalized family. No guard or source conclusion is supplied.
The reference torus and original selected-source recognition are separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeANormalizedPairedWordR10
open Matrix PairedCyclicProductToralDomainR9 TypeANormalizedPairedMatrixR10
open GeneralLinearWeightCentralizerR6 LangFixedTransporterR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (r n : ℕ) (hn : 0<n) (k : ℕ) (hk : 0<k)
  (b : Index r → Bool) (e : Index r → Equiv.Perm (Fin n))
  (H : Index r → GeneralLinearGroup (Fin n) L) (w : Fin n → ℤ)

/-- The primal point map uses target-indexed corrections with predecessor source. -/
def primalPoint : MulAut (Index r → GeneralLinearGroup (Fin n) L) :=
  TypeACorrectedWordPointsR9.primalAut (Index r) (Fin n) L p (next r).symm
    (fun _=>k) (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j))
    (TypeAUniformWordFixedFiniteR9.framedInner L (Index r) (Fin n) p k
      (next r).symm (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j)) H)

/-- The opposite point map has successor source and inverse local permutations. -/
def dualPoint : MulAut (Index r → ProjGenLinGroup (Fin n) L) :=
  TypeACorrectedWordPointsR9.dualAut (Index r) (Fin n) L p (next r)
    (fun _=>k) b (fun j=>(e j).symm) (fun _=>1)

theorem primal_square (g : Index r → GeneralLinearGroup (Fin n) L) :
    primalPoint L p r n k b e H g =
      primalPolynomial L p (matrixData L p r n hn k hk b e H w) L g := by
  rw [primal_eq_framed]
  exact TypeACorrectedWordPointsR9.primal_square (Index r) (Fin n) L p
    (next r).symm (fun _=>k) (fun j=>b ((next r).symm j))
    (fun j=>e ((next r).symm j))
    (TypeAUniformWordFixedFiniteR9.framedInner L (Index r) (Fin n) p k
      (next r).symm (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j)) H) g

theorem dual_square (g : Index r → GeneralLinearGroup (Fin n) L) :
    dualPoint L p r n k b e (fun j=>ProjGenLinGroup.mk (g j)) =
      fun j=>ProjGenLinGroup.mk
        (dualPolynomial L p (matrixData L p r n hn k hk b e H w) L g j) := by
  rw [dual_eq_bare]
  simpa only [dualPoint, BareCyclicGLPolynomialPeriodR9.bare,
    one_mul, mul_one, inv_one] using
    TypeACorrectedWordPointsR9.dual_square (Index r) (Fin n) L p
      (next r) (fun _=>k) b (fun j=>(e j).symm) (fun _=>1) g

variable (he : ∀j i h, w (e j i)=w (e j h) ↔ w i=w h)
  (hH : ∀j, H j ∈ centralizer (Fin n) w L)

include he hH in
theorem primal_levi (A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A)
    (hg : ∀j, g j ∈ centralizer (Fin n) w A) (j : Index r) :
    primalPolynomial L p (matrixData L p r n hn k hk b e H w) A g j ∈
      centralizer (Fin n) w A := by
  rw [primal_eq_framed]
  exact TypeAFramedWordLeviR9.polynomial_mem (Fin n) w A L p (Index r)
    (fun _=>k) (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j))
    (next r).symm H (fun j=>he ((next r).symm j)) hH g hg j

include he in
theorem dual_levi (A : Type) [CommRing A] [Algebra L A]
    (g : Index r → GeneralLinearGroup (Fin n) A)
    (hg : ∀j, g j ∈ centralizer (Fin n) w A) (j : Index r) :
    dualPolynomial L p (matrixData L p r n hn k hk b e H w) A g j ∈
      centralizer (Fin n) w A := by
  rw [dual_eq_bare]
  exact TypeAFramedWordLeviR9.matrixWord_mem (Fin n) w A L p k (b j) (e j).symm
    (inverse_fibres (r:=r) (n:=n) (e:=e) (w:=w) he j) (g (next r j)) (hg (next r j))

include F in
theorem primal_positive_power :
    ∃m t : ℕ, 0<m ∧ 0<t ∧ ∀(A : Type) [CommRing A] [Algebra L A]
      (g : Index r → GeneralLinearGroup (Fin n) A),
      (primalPolynomial L p (matrixData L p r n hn k hk b e H w) A)^[m] g =
        fun j=>GeneralLinearGroup.map
          (SpecialLinearPolynomialActionsR8.scalarPower L p t A) (g j) := by
  obtain ⟨m,t,hm,ht,hpow⟩ := TypeAFiniteFramedWordPeriodR9.exists_positive_power
    F L (Index r) (Fin n) p k hk (next r).symm
    (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j)) H
  refine ⟨m,t,hm,ht,?_⟩
  intro A _ _ g
  have hf : primalPolynomial L p (matrixData L p r n hn k hk b e H w) A =
      TypeAFramePolynomialConjugationR9.polynomial (Index r) (Fin n) L p
        (fun _=>k) (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j))
        (next r).symm H A :=
    funext (fun x=>primal_eq_framed L p r n hn k hk b e H w A x)
  rw [hf]
  exact hpow A g

theorem dual_positive_power :
    ∃m t : ℕ, 0<m ∧ 0<t ∧ ∀(A : Type) [CommRing A] [Algebra L A]
      (g : Index r → GeneralLinearGroup (Fin n) A),
      (dualPolynomial L p (matrixData L p r n hn k hk b e H w) A)^[m] g =
        fun j=>GeneralLinearGroup.map
          (SpecialLinearPolynomialActionsR8.scalarPower L p t A) (g j) := by
  obtain ⟨m,t,hm,ht,hpow⟩ := BareCyclicGLPolynomialPeriodR9.exists_positive_power
    (Index r) (Fin n) L p k hk (next r) b (fun j=>(e j).symm)
  refine ⟨m,t,hm,ht,?_⟩
  intro A _ _ g
  have hf : dualPolynomial L p (matrixData L p r n hn k hk b e H w) A =
      BareCyclicGLPolynomialPeriodR9.bare (Index r) (Fin n) L p k
        (next r) b (fun j=>(e j).symm) A :=
    funext (fun x=>dual_eq_bare L p r n hn k hk b e H w A x)
  rw [hf]
  exact hpow A g

include F hk in
theorem primal_finite : Finite (fixedSubgroup (primalPoint L p r n k b e H)) :=
  TypeAUniformWordFixedFiniteR9.framed_primal_finite F L (Index r) (Fin n) p k hk
    (next r).symm (fun j=>b ((next r).symm j)) (fun j=>e ((next r).symm j)) H

include F hk in
theorem dual_finite : Finite (fixedSubgroup (dualPoint L p r n k b e)) :=
  TypeAUniformWordFixedFiniteR9.bare_dual_finite F L (Index r) (Fin n) p k hk
    (next r) b (fun j=>(e j).symm)

/-- All raw word guards are derived from actual matrices and the finite base. -/
def wordDatum : WordDatum L p r n where
  toMatrixData := matrixData L p r n hn k hk b e H w
  primal := primalPoint L p r n k b e H
  dual := dualPoint L p r n k b e
  primal_square := primal_square L p r n hn k hk b e H w
  dual_square := dual_square L p r n hn k hk b e H w
  primal_levi := primal_levi L p r n hn k hk b e H w he hH
  dual_levi := dual_levi L p r n hn k hk b e H w he
  primal_positive_power := primal_positive_power F L p r n hn k hk b e H w
  dual_positive_power := dual_positive_power L p r n hn k hk b e H w
  finite_primal := primal_finite F L p r n k hk b e H
  finite_dual := dual_finite F L p r n k hk b e

end Feit.TypeANormalizedPairedWordR10
