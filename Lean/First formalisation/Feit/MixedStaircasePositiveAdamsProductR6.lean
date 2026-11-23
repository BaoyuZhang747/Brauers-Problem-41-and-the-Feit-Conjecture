import Feit.StaircasePositiveAdamsProductR6

/-! The full positive-letter product expansion for genuinely varying
staircase heights. The independent corner choices have dependent finite
types, and the coefficient budget is the original weighted removed degree.
This is the polynomial expansion used after the chosen alphabet's omega;
it assumes neither a surviving allocation nor a character value. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MixedStaircasePositiveAdamsProductR6
open Polynomial FiniteNewtonDeterminantR3 FiniteSchurAdamsOneBoxR6
open StaircaseSubsetDiagramsR6 StaircaseYoungDiagramsR2
open StaircasePositiveAdamsProductR6

variable {O : Type*} [Fintype O]
variable {A : Type*} [CommRing A] [Algebra ℚ A]

def allocationDegree (d a : O → ℕ) (s : ∀ o, Finset (Fin (a o))) : ℕ :=
  ∑ o, d o * (s o).card

def positiveAllocationWeight (P : O → ℕ → A) (w : O → A)
    (a : O → ℕ) (s : ∀ o, Finset (Fin (a o))) : A :=
  ∏ o, diagramExpression (P o) (stripDiagram (a o) (s o)) * (w o)^(s o).card

theorem full_product (d : O → ℕ) (P : O → ℕ → A) (w : O → A) (a : O → ℕ) :
    (∏ o, diagramExpression (adamsLetter (P o) (d o) (fun j => (w o)^j)) (staircase (a o))) =
      ∑ s : ∀ o, Finset (Fin (a o)),
        C (positiveAllocationWeight P w a s) * X^(allocationDegree d a s) := by
  simp_rw [staircase_positiveAdams_full]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem full_product_coeff (d : O → ℕ) (P : O → ℕ → A) (w : O → A)
    (a : O → ℕ) (e : ℕ) :
    (∏ o, diagramExpression (adamsLetter (P o) (d o) (fun j => (w o)^j))
      (staircase (a o))).coeff e =
      ∑ s ∈ (Finset.univ.filter fun s : ∀ o, Finset (Fin (a o)) =>
        allocationDegree d a s=e), positiveAllocationWeight P w a s := by
  rw [full_product, finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_C_mul_X_pow]
  by_cases he : allocationDegree d a s=e
  · simp [he]
  · simp [he, Ne.symm he]

end Feit.MixedStaircasePositiveAdamsProductR6
