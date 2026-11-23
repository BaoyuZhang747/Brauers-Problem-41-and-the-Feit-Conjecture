import Feit.QuadraticHermitianPairIsometryR3
import Mathlib.Data.Matrix.Block

/-! Norm normalization of genuine fixed central coordinates and explicit
block-diagonal assembly of matrix units. The Gram identity for a direct sum
is proved by matrix multiplication, not supplied as a form-classification
assumption. -/

noncomputable section
namespace Feit.QuadraticHermitianBlockAssemblyR3
open QuadraticFiniteFieldTraceOneR2 SignedHermitianCoefficientRatiosR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

def lineScale (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) : Kˣ :=
  (exists_norm_unit F K hquad c⁻¹ (inv_ne_zero hc)
    (by rw [map_inv₀, hfixed])).choose

theorem lineScale_norm (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) :
    sigma F K hquad (lineScale F K hquad c hc hfixed : K) *
      (lineScale F K hquad c hc hfixed : K) = c⁻¹ :=
  (exists_norm_unit F K hquad c⁻¹ (inv_ne_zero hc)
    (by rw [map_inv₀, hfixed])).choose_spec

def lineForm (c : K) : Matrix (Fin 1) (Fin 1) K := fun _ _ => c

def lineMatrix (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) :
    Matrix (Fin 1) (Fin 1) K := fun _ _ => (lineScale F K hquad c hc hfixed : K)

theorem lineMatrix_gram (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) :
    ((lineMatrix F K hquad c hc hfixed).map (sigma F K hquad)).transpose *
      lineForm K c * lineMatrix F K hquad c hc hfixed = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
    Matrix.map_apply, lineMatrix, lineForm, Matrix.one_apply_eq]
  rw [mul_right_comm, lineScale_norm, inv_mul_cancel₀ hc]

theorem lineMatrix_isUnit (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) :
    IsUnit (lineMatrix F K hquad c hc hfixed) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse (lineMatrix_gram F K hquad c hc hfixed))

def lineIsometry (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) :
    (Matrix (Fin 1) (Fin 1) K)ˣ := (lineMatrix_isUnit F K hquad c hc hfixed).unit

theorem lineIsometry_val (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) :
    (lineIsometry F K hquad c hc hfixed).val = lineMatrix F K hquad c hc hfixed :=
  (lineMatrix_isUnit F K hquad c hc hfixed).unit_spec

theorem lineIsometry_gram (c : K) (hc : c ≠ 0) (hfixed : sigma F K hquad c = c) :
    (((lineIsometry F K hquad c hc hfixed).val).map (sigma F K hquad)).transpose *
      lineForm K c * (lineIsometry F K hquad c hc hfixed).val = 1 := by
  rw [lineIsometry_val]
  exact lineMatrix_gram F K hquad c hc hfixed

section Blocks
variable {B : Type*} [Fintype B] [DecidableEq B]
    (n : B → Type*) [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]

omit [Field F] [Finite F] [Algebra F K] hquad in
/-- Literal block-diagonal assembly, including its actual inverse. -/
def blockDiagonalUnit (P : ∀ b, (Matrix (n b) (n b) K)ˣ) :
    (Matrix (Σ b, n b) (Σ b, n b) K)ˣ where
  val := Matrix.blockDiagonal' (fun b => (P b).val)
  inv := Matrix.blockDiagonal' (fun b => (P b).inv)
  val_inv := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.val_inv]
    exact Matrix.blockDiagonal'_one
  inv_val := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [Units.inv_val]
    exact Matrix.blockDiagonal'_one

theorem blockDiagonalUnit_gram (P : ∀ b, (Matrix (n b) (n b) K)ˣ)
    (H : ∀ b, Matrix (n b) (n b) K) :
    (((blockDiagonalUnit K n P).val).map (sigma F K hquad)).transpose *
      Matrix.blockDiagonal' H * (blockDiagonalUnit K n P).val =
        Matrix.blockDiagonal' (fun b => (((P b).val).map (sigma F K hquad)).transpose *
          H b * (P b).val) := by
  change (((Matrix.blockDiagonal' (fun b => (P b).val)).map _).transpose *
    Matrix.blockDiagonal' H) * Matrix.blockDiagonal' (fun b => (P b).val) = _
  rw [Matrix.blockDiagonal'_map _ _ (map_zero _), Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]

end Blocks
end Feit.QuadraticHermitianBlockAssemblyR3
