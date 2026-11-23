import Feit.StaircaseAdamsProductR6

/-! Positive-letter expansion needed after omega acts on the chosen alphabet.
The chosen signed power-sum atom loses its sign under omega, so the remaining
coefficient is w^card, not the raw negative-letter factor (-1)^((d-1)*card).
This module proves the literal polynomial identity from the existing full
positive-letter staircase determinant expansion; it does not identify a raw
one-alphabet evaluation with a theta functional. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircasePositiveAdamsProductR6
open Polynomial FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6
open FiniteSchurAdamsOneBoxR6 StaircaseFullRowExpansionR6
open StaircaseSubsetDiagramsR6 StaircaseYoungDiagramsR2 StaircaseAdamsProductR6

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem staircase_positiveAdams_full (P : ℕ → A) (d : ℕ) (w : A) (a : ℕ) :
    diagramExpression (adamsLetter P d (fun j => w^j)) (staircase a) =
      ∑ s : Finset (Fin a), C (diagramExpression P (stripDiagram a s) * w^s.card) *
        X^(d*s.card) := by
  let f : A[X] →ₐ[ℚ] A[X] :=
    (Polynomial.aeval (C w * X^d) : A[X] →ₐ[A] A[X]).restrictScalars ℚ
  have hC (z : A) : f (C z) = C z := by simp [f]
  have hX : f X = C w * X^d := by simp [f]
  have hatom : (fun j => f (oneLetter P j)) = adamsLetter P d (fun j => w^j) := by
    funext j
    rw [oneLetter, map_add, map_pow, hC, hX]
    simp only [adamsLetter, mul_pow, ← map_pow, ← pow_mul]
  have he := map_diagramExpression f (oneLetter P) (staircase a)
  rw [hatom] at he
  rw [← he, staircase_oneLetter_full, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, map_pow, hC, hX, determinant_stripRows,
    mul_pow, ← map_pow, ← pow_mul, map_mul]
  ring

variable {O : Type*} [Fintype O]

def positiveAllocationWeight (P : O → ℕ → A) (w : O → A)
    {a : ℕ} (s : O → Finset (Fin a)) : A :=
  ∏ o, diagramExpression (P o) (stripDiagram a (s o)) * (w o)^(s o).card

theorem full_product (d : O → ℕ) (P : O → ℕ → A) (w : O → A) (a : ℕ) :
    (∏ o, diagramExpression (adamsLetter (P o) (d o) (fun j => (w o)^j)) (staircase a)) =
      ∑ s : O → Finset (Fin a), C (positiveAllocationWeight P w s) * X^(allocationDegree d s) := by
  simp_rw [staircase_positiveAdams_full]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem full_product_coeff (d : O → ℕ) (P : O → ℕ → A) (w : O → A) (a e : ℕ) :
    (∏ o, diagramExpression (adamsLetter (P o) (d o) (fun j => (w o)^j)) (staircase a)).coeff e =
      ∑ s ∈ (Finset.univ.filter fun s : O → Finset (Fin a) => allocationDegree d s=e),
        positiveAllocationWeight P w s := by
  rw [full_product, finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_C_mul_X_pow]
  by_cases he : allocationDegree d s=e
  · simp [he]
  · simp [he, Ne.symm he]

end Feit.StaircasePositiveAdamsProductR6
