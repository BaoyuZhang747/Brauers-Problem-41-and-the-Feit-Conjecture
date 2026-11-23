import Feit.FiniteNewtonOneLetterR6
import Mathlib.Algebra.Polynomial.Derivative

/-! Literal degree-one branching for the existing finite Jacobi--Trudi
determinant.  The right side decrements one actual positive row at a time;
no partition-branching formula is assumed. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteSchurOneBoxR6
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 Polynomial

variable {A : Type*} [CommRing A]

theorem coeff_one_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → A[X]) :
    (∏ j ∈ s, f j).coeff 1 =
      ∑ i ∈ s, ∏ j ∈ s, if j = i then (f j).coeff 1 else (f j).coeff 0 := by
  have hd := congrArg (fun p : A[X] => p.coeff 0)
    (Polynomial.derivative_prod_finset (s := s) (f := f))
  simp only [coeff_derivative, Nat.cast_zero, zero_add, mul_one,
    finsetSum_coeff, mul_coeff_zero, coeff_zero_prod] at hd
  rw [hd]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul s _ hi]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.mem_erase.mp hj).1]
  · simp

private theorem det_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) :
    M.det = ∑ e : Equiv.Perm ι, (Equiv.Perm.sign e : ℤ) • ∏ i, M i (e i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

theorem det_coeff_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A[X]) :
    M.det.coeff 1 = ∑ i, Matrix.det
      (Matrix.updateRow (fun j k => (M j k).coeff 0) i
        (fun k => (M i k).coeff 1)) := by
  rw [det_rows, finsetSum_coeff]
  simp_rw [coeff_smul, coeff_one_prod, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [det_rows]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp [Matrix.updateRow]
  · simp [Matrix.updateRow, h]

variable [Algebra ℚ A]

theorem determinant_onebox {r : ℕ} (P : ℕ → A) (μ : Fin r → ℕ)
    (hμ : ∀ i, 0 < μ i) :
    (determinant (oneLetter P) μ).coeff 1 =
      ∑ i, determinant P (Function.update μ i (μ i - 1)) := by
  classical
  rw [determinant, det_coeff_one]
  apply Finset.sum_congr rfl
  intro i _
  unfold determinant
  congr 1
  ext j k
  by_cases h : j = i
  · subst j
    simp only [Matrix.updateRow, Matrix.of_apply, matrix,
      signedComplete_coeff_one, Function.update_self]
    congr 1
    have := hμ i
    omega
  · simp only [Matrix.updateRow, Matrix.of_apply, matrix,
      signedComplete_coeff_zero, Function.update_of_ne h]

end Feit.FiniteSchurOneBoxR6
