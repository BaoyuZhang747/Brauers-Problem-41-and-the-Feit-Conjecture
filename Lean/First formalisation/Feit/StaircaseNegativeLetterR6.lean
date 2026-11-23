import Feit.StaircaseSubsetDiagramsR6
import Feit.FiniteSchurAdamsOneBoxR6
import Feit.FiniteGreenNumeratorBoundsR3

/-! Full negative-letter and signed Adams expansions of the actual staircase
Schur determinant. The sign in degree j is retained: the signed Adams power
is a negative letter, not a positive letter with an unchanged coefficient. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircaseNegativeLetterR6
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 FiniteNewtonOneLetterFullR6
open StaircaseFullRowExpansionR6 StaircaseSubsetDiagramsR6 StaircaseYoungDiagramsR2
open FiniteSchurAdamsOneBoxR6 Polynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def subLetter (P : ℕ → A) (x : A) (j : ℕ) : A := P j - x^j

theorem signedComplete_subLetter (P : ℕ → A) (x : A) (d : ℤ) :
    signedComplete (subLetter P x) d =
      signedComplete P d - x * signedComplete P (d-1) := by
  let f : A[X] →ₐ[ℚ] A := (Polynomial.aeval x).restrictScalars ℚ
  have hf (j : ℕ) : f (oneLetter (subLetter P x) j) = P j := by
    simp [f, oneLetter, subLetter]
  have hp : (fun j => f (oneLetter (subLetter P x) j)) = P := funext hf
  have h := congrArg f (signedComplete_oneLetter_step (subLetter P x) d)
  rw [map_signedComplete, hp, map_add, map_mul, map_signedComplete, hp] at h
  have hC (y : A) : f (C y) = y := by simp [f]
  have hX : f X = x := by simp [f]
  rw [hC, hX] at h
  exact eq_sub_of_add_eq h.symm

theorem determinant_subLetter (P : ℕ → A) (x : A) (a : ℕ) :
    determinant (subLetter P x) (fun i : Fin a => a-i.val) =
      ∑ s : Finset (Fin a), determinant P (stripRows a s) * (-x)^s.card := by
  let f : A[X] →ₐ[ℚ] A := (Polynomial.aeval (-x)).restrictScalars ℚ
  have h := congrArg f (linearRows_det_expansion P a)
  rw [AlgHom.map_det, map_sum] at h
  have hmat : f.mapMatrix (linearRows P a) =
      matrix (subLetter P x) (fun i : Fin a => a-i.val) := by
    rw [staircase_matrix]
    ext i j
    change f (linearRows P a i j) = signedComplete (subLetter P x) (staircaseIndex a i j)
    simp only [linearRows, map_add, map_mul, signedComplete_subLetter]
    simp [f, sub_eq_add_neg]
  rw [hmat] at h
  simpa [determinant, f] using h

theorem staircase_subLetter_diagrams (P : ℕ → A) (x : A) (a : ℕ) :
    diagramExpression (subLetter P x) (staircase a) =
      ∑ s : Finset (Fin a), diagramExpression P (stripDiagram a s) * (-x)^s.card := by
  have hh : (staircase a).colLen 0 = a := by
    rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen]
    omega
  conv_lhs => unfold diagramExpression
  rw [hh]
  simp only [staircase_rowLen]
  rw [determinant_subLetter]
  simp only [determinant_stripRows]

omit [Algebra ℚ A] in
theorem sign_pred (n : ℕ) (hn : 0<n) : (-1 : A)^(n-1) = -((-1 : A)^n) := by
  have hp := pow_succ (-1 : A) (n-1)
  rw [show n-1+1=n by omega] at hp
  simp only [mul_neg, mul_one] at hp
  rw [hp, neg_neg]

omit [Algebra ℚ A] in
theorem signedAdams_eq_subLetter_positive (P : ℕ → A) (d : ℕ) (hd : 0<d)
    (w : A) (j : ℕ) (hj : 0<j) :
    signedAdamsLetter P d w j =
      subLetter (fun k => C (P k)) (C ((-1:A)^d*w) * X^d) j := by
  rw [signedAdamsLetter, adamsLetter, subLetter, sign_pred (d*j) (Nat.mul_pos hd hj)]
  simp only [mul_pow, ← map_pow, ← pow_mul, map_neg, neg_mul]
  ring

theorem staircase_signedAdams_full (P : ℕ → A) (d : ℕ) (hd : 0<d) (w : A) (a : ℕ) :
    diagramExpression (signedAdamsLetter P d w) (staircase a) =
      ∑ s : Finset (Fin a),
        C (diagramExpression P (stripDiagram a s) * (((-1:A)^(d-1)*w)^s.card)) *
          X^(d*s.card) := by
  have he : diagramExpression (signedAdamsLetter P d w) (staircase a) =
      diagramExpression (subLetter (fun j => C (P j)) (C ((-1:A)^d*w)*X^d))
        (staircase a) := by
    apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
    intro j hj _
    exact signedAdams_eq_subLetter_positive P d hd w j (by omega)
  rw [he, staircase_subLetter_diagrams]
  apply Finset.sum_congr rfl
  intro s _
  have hm := map_diagramExpression (Polynomial.CAlgHom : A →ₐ[ℚ] A[X]) P (stripDiagram a s)
  simp only [CAlgHom_apply] at hm
  rw [← hm]
  change C (diagramExpression P (stripDiagram a s)) * (-(C ((-1:A)^d*w)*X^d))^s.card = _
  have hx : -(C ((-1:A)^d*w)*X^d) = C ((-1:A)^(d-1)*w)*X^d := by
    rw [sign_pred d hd]
    simp only [neg_mul, map_neg]
  rw [hx, mul_pow, ← map_pow, ← pow_mul, map_mul]
  ring

end Feit.StaircaseNegativeLetterR6
