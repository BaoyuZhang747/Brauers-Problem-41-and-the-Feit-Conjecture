import Feit.ImportedMvPolynomialExpandR6
import Feit.FiniteDualJacobiTrudiInputR6
import Feit.FiniteNewtonScalarR6
import Feit.FiniteGreenNumeratorBoundsR3

/-! Literal signed Adams powers in the original Fourier numerator. The
result is a scalar sign times the expanded Schur polynomial of the transposed
Newton diagram. This distinction is essential: a Newton residual diagram
is not the same label as its corresponding ordinary unipotent character.
Only the registered universal dual Jacobi--Trudi input is used. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSignedAdamsSchurR6
open MvPolynomial FiniteNewtonDeterminantR3 FiniteNewtonScalarR6
open FiniteDualJacobiTrudiInputR6 FiniteJacobiTrudiR3

variable (σ : Type*) [Fintype σ] [DecidableEq σ]
  (R : Type*) [CommRing R] [Algebra ℚ R]

omit [DecidableEq σ] [Algebra ℚ R] in
theorem expand_psum (w j : ℕ) :
    expand w (psum σ R j) = psum σ R (w*j) := by
  simp only [psum, map_sum, map_pow, expand_X, ← pow_mul]

theorem signed_exponent (w j : ℕ) (hw : 0 < w) (hj : 0 < j) :
    w*j-1 = (w-1)*j + (j-1) := by
  have he : w = (w-1)+1 := by omega
  rw [he, Nat.add_mul, one_mul]
  simp only [Nat.add_sub_cancel]
  omega

omit [DecidableEq σ] [Algebra ℚ R] in
theorem signed_power_scaled (w j : ℕ) (hw : 0 < w) (hj : 0 < j) :
    (-1 : R)^(w*j-1) • psum σ R (w*j) =
      (C ((-1 : R)^(w-1)))^j *
        expand w ((-1 : R)^(j-1) • psum σ R j) := by
  simp only [smul_eq_C_mul]
  rw [map_mul (expand w), expand_C, expand_psum, signed_exponent w j hw hj]
  simp only [pow_add, map_mul, map_pow, pow_mul]
  ring

variable (hdual : DualJacobiTrudiInput)
include hdual in
theorem diagram_signed_adams (w : ℕ) (hw : 0 < w) (μ : YoungDiagram) :
    diagramExpression (fun j => (-1 : R)^(w*j-1) • psum σ R (w*j)) μ =
      (-1 : R)^((w-1)*μ.card) • expand w (schur σ R μ.transpose) := by
  let P : ℕ → MvPolynomial σ R :=
    fun j => expand w ((-1 : R)^(j-1) • psum σ R j)
  have he : diagramExpression (fun j => (-1 : R)^(w*j-1) • psum σ R (w*j)) μ =
      diagramExpression (fun j => (C ((-1 : R)^(w-1)))^j * P j) μ := by
    apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
    intro j hj _
    exact signed_power_scaled σ R w j hw (Nat.succ_le_iff.mp hj)
  rw [he, diagramExpression_scaled]
  have hmap : diagramExpression P μ = expand w (schur σ R μ.transpose) := by
    have hm := map_diagramExpression ((expand w (σ:=σ) (R:=R)).restrictScalars ℚ)
      (fun j => (-1 : R)^(j-1) • psum σ R j) μ
    rw [signedNewton_eq_schur_transpose σ R hdual μ] at hm
    exact hm.symm
  rw [hmap]
  simp only [smul_eq_C_mul, ← map_pow, ← pow_mul]

include hdual in
theorem product_signed_adams {O : Type*} [Fintype O]
    (w : O → ℕ) (hw : ∀ o, 0 < w o) (μ : O → YoungDiagram) :
    (∏ o, diagramExpression (fun j => (-1 : R)^(w o*j-1) • psum σ R (w o*j)) (μ o)) =
      (-1 : R)^(∑ o, (w o-1)*(μ o).card) •
        ∏ o, expand (w o) (schur σ R (μ o).transpose) := by
  simp_rw [diagram_signed_adams σ R hdual _ (hw _)]
  simp only [smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum]

end Feit.FiniteSignedAdamsSchurR6
