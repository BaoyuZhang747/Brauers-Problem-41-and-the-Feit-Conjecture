import Feit.StaircaseOneBoxBranchingR6
import Mathlib.Algebra.Polynomial.Expand

/-! The first nonconstant coefficient after the literal signed degree-d
Adams substitution in Newton powers. No Adams transport or branching input
is assumed. The sign and scalar weight are retained in the coefficient. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteSchurAdamsOneBoxR6
open Polynomial FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6
open FiniteSchurOneBoxR6 StaircaseOneBoxBranchingR6 StaircaseYoungDiagramsR2

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem complete_first_coefficients_congr (P Q : ℕ → A[X])
    (h0 : ∀ j, 0<j → (P j).coeff 0 = (Q j).coeff 0)
    (h1 : ∀ j, 0<j → (P j).coeff 1 = (Q j).coeff 1) (n : ℕ) :
    (complete P n).coeff 0 = (complete Q n).coeff 0 ∧
      (complete P n).coeff 1 = (complete Q n).coeff 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [complete_zero, and_self]
    | succ n =>
      constructor
      · rw [complete_succ, complete_succ, coeff_smul, coeff_smul,
          finsetSum_coeff, finsetSum_coeff]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_coeff_zero, mul_coeff_zero, h0 _ (by omega),
          (ih (n-i.val) (by omega)).1]
      · rw [complete_succ, complete_succ, coeff_smul, coeff_smul,
          finsetSum_coeff, finsetSum_coeff]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_coeff_one, mul_coeff_one, h0 _ (by omega), h1 _ (by omega),
          (ih (n-i.val) (by omega)).1, (ih (n-i.val) (by omega)).2]

theorem signedComplete_first_coefficients_congr (P Q : ℕ → A[X])
    (h0 : ∀ j, 0<j → (P j).coeff 0 = (Q j).coeff 0)
    (h1 : ∀ j, 0<j → (P j).coeff 1 = (Q j).coeff 1) (d : ℤ) :
    (signedComplete P d).coeff 0 = (signedComplete Q d).coeff 0 ∧
      (signedComplete P d).coeff 1 = (signedComplete Q d).coeff 1 := by
  unfold signedComplete
  split_ifs
  · exact complete_first_coefficients_congr P Q h0 h1 _
  · exact ⟨rfl,rfl⟩

theorem diagramExpression_coeff_one_congr (P Q : ℕ → A[X])
    (h0 : ∀ j, 0<j → (P j).coeff 0 = (Q j).coeff 0)
    (h1 : ∀ j, 0<j → (P j).coeff 1 = (Q j).coeff 1) (μ : YoungDiagram) :
    (diagramExpression P μ).coeff 1 = (diagramExpression Q μ).coeff 1 := by
  classical
  unfold diagramExpression determinant
  rw [det_coeff_one, det_coeff_one]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext j k
  simp only [Matrix.updateRow, Matrix.of_apply, Function.update_apply]
  split_ifs
  · exact (signedComplete_first_coefficients_congr P Q h0 h1 _).2
  · exact (signedComplete_first_coefficients_congr P Q h0 h1 _).1

theorem coeff_one_comp_scale (f : A[X]) (c : A) :
    (f.comp (C c * X)).coeff 1 = c * f.coeff 1 := by
  have hc (g : A[X]) : g.coeff 1 = g.derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [hc, derivative_comp, eval_mul, eval_comp]
  simp only [eval_mul, eval_C, eval_X, mul_zero, derivative_mul,
    derivative_C, derivative_X, zero_mul, mul_one, zero_add]
  rw [← hc]

def weightedLetter (P : ℕ → A) (w : ℕ → A) (j : ℕ) : A[X] :=
  C (P j) + C (w j) * X^j

theorem weightedLetter_staircase (P w : ℕ → A) (a : ℕ) :
    (diagramExpression (weightedLetter P w) (staircase a)).coeff 1 =
      w 1 * ∑ t : Fin a, diagramExpression P (cornerDeleted a t) := by
  let f : A[X] →ₐ[ℚ] A[X] :=
    (Polynomial.aeval (C (w 1) * X) : A[X] →ₐ[A] A[X]).restrictScalars ℚ
  have hf (g : A[X]) : f g = g.comp (C (w 1) * X) := rfl
  have he := map_diagramExpression f (oneLetter P) (staircase a)
  have hcomp : (diagramExpression (weightedLetter P w) (staircase a)).coeff 1 =
      (diagramExpression (fun j => f (oneLetter P j)) (staircase a)).coeff 1 := by
    apply diagramExpression_coeff_one_congr
    · intro j hj
      simp [weightedLetter, hf, oneLetter, add_comp, C_comp, pow_comp,
        X_comp, mul_pow, ← map_pow, show 0 ≠ j by omega]
    · intro j hj
      simp [weightedLetter, hf, oneLetter, add_comp, C_comp, pow_comp,
        X_comp, mul_pow, ← map_pow]
      split_ifs with h
      · subst j
        simp
      · rfl
  rw [hcomp, ← he, hf, coeff_one_comp_scale, staircase_onebox]

def adamsLetter (P : ℕ → A) (d : ℕ) (w : ℕ → A) (j : ℕ) : A[X] :=
  C (P j) + C (w j) * X^(d*j)

theorem diagramExpression_adamsLetter (P w : ℕ → A) (d : ℕ) (μ : YoungDiagram) :
    diagramExpression (adamsLetter P d w) μ =
      Polynomial.expand A d (diagramExpression (weightedLetter P w) μ) := by
  have he := map_diagramExpression ((Polynomial.expand A d).restrictScalars ℚ)
    (weightedLetter P w) μ
  symm
  change ((Polynomial.expand A d).restrictScalars ℚ)
    (diagramExpression (weightedLetter P w) μ) = _
  rw [he]
  apply congrArg (fun U => diagramExpression U μ)
  funext j
  simp [weightedLetter, adamsLetter, pow_mul]

theorem adamsLetter_coeff_of_not_dvd (P w : ℕ → A) (d : ℕ) (hd : 0<d)
    (μ : YoungDiagram) (e : ℕ) (he : ¬ d ∣ e) :
    (diagramExpression (adamsLetter P d w) μ).coeff e = 0 := by
  rw [diagramExpression_adamsLetter, coeff_expand hd, if_neg he]

theorem adamsLetter_staircase (P w : ℕ → A) (d : ℕ) (hd : 0<d) (a : ℕ) :
    (diagramExpression (adamsLetter P d w) (staircase a)).coeff d =
      w 1 * ∑ t : Fin a, diagramExpression P (cornerDeleted a t) := by
  rw [diagramExpression_adamsLetter]
  have he := Polynomial.coeff_expand_mul hd
    (diagramExpression (weightedLetter P w) (staircase a)) 1
  simpa only [one_mul, weightedLetter_staircase] using he

def signedAdamsLetter (P : ℕ → A) (d : ℕ) (w : A) : ℕ → A[X] :=
  adamsLetter P d (fun j => (-1:A)^(d*j-1) * w^j)

theorem signedAdamsLetter_staircase (P : ℕ → A) (d : ℕ) (hd : 0<d)
    (w : A) (a : ℕ) :
    (diagramExpression (signedAdamsLetter P d w) (staircase a)).coeff d =
      ((-1:A)^(d-1) * w) *
        ∑ t : Fin a, diagramExpression P (cornerDeleted a t) := by
  simpa only [signedAdamsLetter, mul_one, pow_one] using
    adamsLetter_staircase P (fun j => (-1:A)^(d*j-1) * w^j) d hd a

theorem signedAdamsLetter_coeff_below (P : ℕ → A) (d : ℕ) (hd : 0<d)
    (w : A) (μ : YoungDiagram) (e : ℕ) (he : 0<e) (hed : e<d) :
    (diagramExpression (signedAdamsLetter P d w) μ).coeff e = 0 := by
  apply adamsLetter_coeff_of_not_dvd P _ d hd μ e
  intro h
  have := Nat.le_of_dvd he h
  omega

end Feit.FiniteSchurAdamsOneBoxR6
