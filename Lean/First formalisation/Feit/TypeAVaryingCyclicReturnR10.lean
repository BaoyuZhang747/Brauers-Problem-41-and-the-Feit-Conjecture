import Feit.TypeACyclicMatrixReturnR10

/-! Coordinate-zero returns for genuinely varying cyclic arrows. The two
orders are literal: primal f(n-1)...f0, opposite f0...f(n-1). No commutation
or invertibility of the functions is assumed. -/
noncomputable section
namespace Feit.TypeAVaryingCyclicReturnR10
variable {X : Type*} (f : ℕ→X→X)

def forward : ℕ→X→X
  | 0 => id
  | n+1 => fun x => f n (forward n x)

def backward : ℕ→X→X
  | 0 => id
  | n+1 => fun x => backward n (f n x)

variable (n : ℕ) (wrap : X→X)

def right (x : Fin (n+1)→X) : Fin (n+1)→X :=
  Fin.cases (wrap (x (Fin.last n))) (fun i=>f i.val (x i.castSucc))

def left (x : Fin (n+1)→X) : Fin (n+1)→X :=
  Fin.lastCases (wrap (x 0)) (fun i=>f i.val (x i.succ))

@[simp] theorem right_zero (x : Fin (n+1)→X) :
    right f n wrap x 0=wrap (x (Fin.last n)) := rfl

@[simp] theorem right_succ (x : Fin (n+1)→X) (i : Fin n) :
    right f n wrap x i.succ=f i.val (x i.castSucc) := rfl

@[simp] theorem left_last (x : Fin (n+1)→X) :
    left f n wrap x (Fin.last n)=wrap (x 0) := by simp [left]

@[simp] theorem left_castSucc (x : Fin (n+1)→X) (i : Fin n) :
    left f n wrap x i.castSucc=f i.val (x i.succ) := by simp [left]

theorem right_partial (x : Fin (n+1)→X) (i : Fin (n+1)) :
    (right f n wrap)^[i.val] x i=forward f i.val (x 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change (right f n wrap)^[i.val] x i.castSucc=forward f i.val (x 0) at ih
    change (right f n wrap)^[i.val+1] x i.succ=forward f (i.val+1) (x 0)
    rw [Function.iterate_succ_apply',right_succ,ih]
    rfl

theorem left_partial (x : Fin (n+1)→X) (i : Fin (n+1)) :
    (left f n wrap)^[i.val] x 0=backward f i.val (x i) := by
  induction i using Fin.induction generalizing x with
  | zero => rfl
  | succ i ih =>
    change ∀x : Fin (n+1)→X,
      (left f n wrap)^[i.val] x 0=backward f i.val (x i.castSucc) at ih
    change (left f n wrap)^[i.val+1] x 0=backward f (i.val+1) (x i.succ)
    rw [Function.iterate_succ_apply,ih,left_castSucc]
    rfl

theorem right_return (x : Fin (n+1)→X) :
    (right f n wrap)^[n+1] x 0=wrap (forward f n (x 0)) := by
  rw [Function.iterate_succ_apply',right_zero]
  exact congrArg wrap (right_partial f n wrap x (Fin.last n))

theorem left_return (x : Fin (n+1)→X) :
    (left f n wrap)^[n+1] x 0=backward f n (wrap (x 0)) := by
  rw [Function.iterate_succ_apply]
  exact (left_partial f n wrap (left f n wrap x) (Fin.last n)).trans
    (congrArg (backward f n) (left_last f n wrap x))

end Feit.TypeAVaryingCyclicReturnR10
