import Feit.TypeAMatrixWordReturnR9

/-! Coordinate-zero return on the literal right and left cyclic products.
The generic function calculation uses forward iterates only. The matrix
specializations hold over every coefficient algebra and retain the exact
ordered wrap E*(v^n)^-1 and the opposite local inverse permutations. -/
noncomputable section
namespace Feit.TypeACyclicMatrixReturnR10

variable {X : Type*} (n : ℕ) (f wrap : X→X)

def right (x : Fin (n+1)→X) : Fin (n+1)→X :=
  Fin.cases (wrap (x (Fin.last n))) (fun i=>f (x i.castSucc))

def left (x : Fin (n+1)→X) : Fin (n+1)→X :=
  Fin.lastCases (wrap (x 0)) (fun i=>f (x i.succ))

@[simp] theorem right_zero (x : Fin (n+1)→X) :
    right n f wrap x 0=wrap (x (Fin.last n)) := rfl

@[simp] theorem right_succ (x : Fin (n+1)→X) (i : Fin n) :
    right n f wrap x i.succ=f (x i.castSucc) := rfl

@[simp] theorem left_last (x : Fin (n+1)→X) :
    left n f wrap x (Fin.last n)=wrap (x 0) := by simp [left]

@[simp] theorem left_castSucc (x : Fin (n+1)→X) (i : Fin n) :
    left n f wrap x i.castSucc=f (x i.succ) := by simp [left]

/-- Before the wrap, the right shift propagates coordinate zero forward. -/
theorem right_partial (x : Fin (n+1)→X) (i : Fin (n+1)) :
    (right n f wrap)^[i.val] x i=f^[i.val] (x 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change (right n f wrap)^[i.val] x i.castSucc=f^[i.val] (x 0) at ih
    change (right n f wrap)^[i.val+1] x i.succ=f^[i.val+1] (x 0)
    rw [Function.iterate_succ_apply',right_succ,ih,Function.iterate_succ_apply']

/-- Before the wrap, the left shift reads the indexed input coordinate. -/
theorem left_partial (x : Fin (n+1)→X) (i : Fin (n+1)) :
    (left n f wrap)^[i.val] x 0=f^[i.val] (x i) := by
  induction i using Fin.induction generalizing x with
  | zero => rfl
  | succ i ih =>
    change ∀x : Fin (n+1)→X, (left n f wrap)^[i.val] x 0=f^[i.val] (x i.castSucc) at ih
    change (left n f wrap)^[i.val+1] x 0=f^[i.val+1] (x i.succ)
    rw [Function.iterate_succ_apply,ih,left_castSucc,Function.iterate_succ_apply]

theorem right_return (x : Fin (n+1)→X) :
    (right n f wrap)^[n+1] x 0=wrap (f^[n] (x 0)) := by
  rw [Function.iterate_succ_apply',right_zero]
  exact congrArg wrap (right_partial n f wrap x (Fin.last n))

theorem left_return (x : Fin (n+1)→X) :
    (left n f wrap)^[n+1] x 0=f^[n] (wrap (x 0)) := by
  rw [Function.iterate_succ_apply]
  exact (left_partial n f wrap (left n f wrap x) (Fin.last n)).trans
    (congrArg (f^[n]) (left_last n f wrap x))

open Matrix TypeATorusForwardConjugationR8 TypeAPrimeGraphWrapChartsR9
variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (A : Type) [CommRing A] [Algebra L A]

/-- Actual primal full matrix return at coordinate zero, on every tuple. -/
theorem primal_matrix_return (k : ℕ) (b epsilon : Bool) (v E : Equiv.Perm I)
    (g : Fin (n+1)→GeneralLinearGroup I A) :
    (right n (matrixWord L I p k b v A)
      (matrixWord L I p k (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹) A))^[n+1] g 0=
      matrixWord L I p (k*(n+1)) epsilon E A (g 0) := by
  rw [right_return]
  exact TypeAMatrixWordReturnR9.primal_return L I p A k n b epsilon v E (g 0)

/-- Actual opposite full matrix return at coordinate zero, with reversed order. -/
theorem dual_matrix_return (k : ℕ) (b epsilon : Bool) (v E : Equiv.Perm I)
    (g : Fin (n+1)→GeneralLinearGroup I A) :
    (left n (matrixWord L I p k b v.symm A)
      (matrixWord L I p k (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹).symm A))^[n+1] g 0=
      matrixWord L I p (k*(n+1)) epsilon E.symm A (g 0) := by
  rw [left_return]
  exact TypeAMatrixWordReturnR9.dual_return L I p A k n b epsilon v E (g 0)

end Feit.TypeACyclicMatrixReturnR10
