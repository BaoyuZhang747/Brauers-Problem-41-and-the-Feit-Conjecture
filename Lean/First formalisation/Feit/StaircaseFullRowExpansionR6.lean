import Feit.FiniteNewtonOneLetterFullR6
import Feit.StaircaseOneBoxBranchingR6
import Mathlib.Data.Fin.Rev

/-! A full one-letter expansion of the actual staircase Jacobi--Trudi
determinant. Adjacent row indices differ by two, so the full Newton recurrence
removes the geometric tail by determinant-preserving row operations. All
subsets of rows then occur, including zero and multiple removed boxes. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircaseFullRowExpansionR6
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 FiniteNewtonOneLetterFullR6
open Polynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem signedComplete_oneLetter_step (P : ℕ → A) (d : ℤ) :
    signedComplete (oneLetter P) d = C (signedComplete P d) +
      X * signedComplete (oneLetter P) (d-1) := by
  ext i
  cases i with
  | zero => simp [signedComplete_coeff_zero]
  | succ i =>
    rw [coeff_add, coeff_C, if_neg (by omega), zero_add, coeff_X_mul,
      signedComplete_oneLetter_coeff, signedComplete_oneLetter_coeff]
    congr 1
    omega

theorem signedComplete_oneLetter_two_steps (P : ℕ → A) (d : ℤ) :
    signedComplete (oneLetter P) d = C (signedComplete P d) +
      X * C (signedComplete P (d-1)) + X^2 * signedComplete (oneLetter P) (d-2) := by
  rw [signedComplete_oneLetter_step P d, signedComplete_oneLetter_step P (d-1),
    show d-1-1=d-2 by omega]
  ring

theorem signedComplete_oneLetter_low (P : ℕ → A) (d : ℤ) (hd : d≤1) :
    signedComplete (oneLetter P) d = C (signedComplete P d) +
      X * C (signedComplete P (d-1)) := by
  rw [signedComplete_oneLetter_two_steps,
    signedComplete_of_neg (oneLetter P) (d-2) (by omega), mul_zero, add_zero]

def staircaseIndex (a : ℕ) (i j : Fin a) : ℤ := a - 2*(i.val : ℤ) + j.val

def linearRows (P : ℕ → A) (a : ℕ) : Matrix (Fin a) (Fin a) A[X] :=
  fun i j => C (signedComplete P (staircaseIndex a i j)) +
    X * C (signedComplete P (staircaseIndex a i j - 1))

theorem staircase_matrix (P : ℕ → A) (a : ℕ) :
    matrix P (fun i : Fin a => a-i.val) =
      fun i j => signedComplete P (staircaseIndex a i j) := by
  ext i j
  change signedComplete P (((a-i.val : ℕ) : ℤ) - i.val + j.val) =
    signedComplete P ((a : ℤ) - 2*i.val + j.val)
  congr 1
  have := i.isLt
  omega

theorem determinant_oneLetter_eq_linearRows (P : ℕ → A) (a : ℕ) :
    determinant (oneLetter P) (fun i : Fin a => a-i.val) = (linearRows P a).det := by
  rw [determinant, staircase_matrix]
  cases a with
  | zero => exact congrArg Matrix.det (Subsingleton.elim _ _)
  | succ n =>
    let M : Matrix (Fin (n+1)) (Fin (n+1)) A[X] :=
      fun i j => signedComplete (oneLetter P) (staircaseIndex (n+1) i j)
    have he : (M.submatrix Fin.revPerm Fin.revPerm).det =
        ((linearRows P (n+1)).submatrix Fin.revPerm Fin.revPerm).det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => X^2)
      · intro j
        change signedComplete (oneLetter P) (staircaseIndex (n+1) (Fin.rev 0) j.rev) = _
        apply signedComplete_oneLetter_low
        unfold staircaseIndex
        simp only [Fin.val_rev, Fin.val_zero]
        have := j.isLt
        omega
      · intro i j
        change signedComplete (oneLetter P)
            (staircaseIndex (n+1) i.succ.rev j.rev) =
          C (signedComplete P (staircaseIndex (n+1) i.succ.rev j.rev)) +
            X*C (signedComplete P (staircaseIndex (n+1) i.succ.rev j.rev-1)) +
            X^2*signedComplete (oneLetter P) (staircaseIndex (n+1) i.castSucc.rev j.rev)
        rw [signedComplete_oneLetter_two_steps]
        congr 3
        unfold staircaseIndex
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        have := i.isLt
        omega
    simpa only [Matrix.det_submatrix_equiv_self] using he

def stripRows (a : ℕ) (s : Finset (Fin a)) (i : Fin a) : ℕ :=
  a-i.val-(if i∈s then 1 else 0)

theorem linearRows_det_expansion (P : ℕ → A) (a : ℕ) :
    (linearRows P a).det =
      ∑ s : Finset (Fin a), C (determinant P (stripRows a s)) * X^s.card := by
  let U : Matrix (Fin a) (Fin a) A[X] :=
    fun i j => X*C (signedComplete P (staircaseIndex a i j-1))
  let V : Matrix (Fin a) (Fin a) A[X] :=
    fun i j => C (signedComplete P (staircaseIndex a i j))
  have hsum : (linearRows P a).det = ∑ s : Finset (Fin a), Matrix.det (s.piecewise U V) := by
    have hm := (Matrix.detRowAlternating (R := A[X]) (n := Fin a)).toMultilinearMap.map_add_univ U V
    change Matrix.det (U+V) = ∑ s : Finset (Fin a), Matrix.det (s.piecewise U V) at hm
    have hl : linearRows P a = U+V := by
      funext i j
      change C (signedComplete P (staircaseIndex a i j)) +
          X*C (signedComplete P (staircaseIndex a i j-1)) =
        X*C (signedComplete P (staircaseIndex a i j-1)) +
          C (signedComplete P (staircaseIndex a i j))
      exact add_comm _ _
    rw [hl]
    exact hm
  rw [hsum]
  apply Finset.sum_congr rfl
  intro s _
  have hmat : s.piecewise U V = fun i j =>
      (if i∈s then (X : A[X]) else 1) * C (matrix P (stripRows a s) i j) := by
    ext i j
    by_cases hi : i∈s
    · simp only [Finset.piecewise, hi, ↓reduceIte, U, matrix, stripRows]
      have he : (((a-i.val-1 : ℕ) : ℤ) - i.val + j.val) = staircaseIndex a i j-1 := by
        unfold staircaseIndex
        have := i.isLt
        omega
      rw [he]
    · simp only [Finset.piecewise, hi, ↓reduceIte, V, matrix, stripRows, Nat.sub_zero, one_mul]
      have he : (((a-i.val : ℕ) : ℤ) - i.val + j.val) = staircaseIndex a i j := by
        unfold staircaseIndex
        have := i.isLt
        omega
      rw [he]
  rw [hmat]
  erw [Matrix.det_mul_column]
  have hprod : (∏ i : Fin a, if i∈s then (X : A[X]) else 1) = X^s.card := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    simp
  change (∏ i : Fin a, if i∈s then (X : A[X]) else 1) *
      ((Polynomial.C : A →+* A[X]).mapMatrix (matrix P (stripRows a s))).det = _
  rw [hprod, ← RingHom.map_det]
  exact mul_comm _ _

theorem staircase_oneLetter_full (P : ℕ → A) (a : ℕ) :
    diagramExpression (oneLetter P) (StaircaseYoungDiagramsR2.staircase a) =
      ∑ s : Finset (Fin a), C (determinant P (stripRows a s)) * X^s.card := by
  have hh : (StaircaseYoungDiagramsR2.staircase a).colLen 0 = a := by
    rw [← YoungDiagram.rowLen_transpose, StaircaseYoungDiagramsR2.staircase_transpose,
      StaircaseYoungDiagramsR2.staircase_rowLen]
    omega
  unfold diagramExpression
  rw [hh]
  simp only [StaircaseYoungDiagramsR2.staircase_rowLen]
  rw [determinant_oneLetter_eq_linearRows, linearRows_det_expansion]

end Feit.StaircaseFullRowExpansionR6
