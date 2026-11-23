import Feit.MatrixWeightTracePairingR2
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Actual weighted anti-diagonal Hermitian adjoints. The reversing
permutation and its nonzero anti-diagonal entries construct the form and
its inverse. Involution, trace covariance and homogeneous-grade preservation
are proved from entries; none is supplied as a conclusion-shaped premise.
-/

noncomputable section
namespace Feit.WeightedReversalHermitianR2
open MatrixWeightTracePairingR2

variable {F K n : Type*} [Field F] [Field K] [Algebra F K]
  [Fintype n] [DecidableEq n] (σ : K ≃ₐ[F] K) (r : Equiv.Perm n)
  (c : n → K)

def reversalMatrix : Matrix n n K := r.toPEquiv.toMatrix
def formMatrix : Matrix n n K := Matrix.diagonal c * reversalMatrix (K := K) r
def inverseFormMatrix : Matrix n n K :=
  reversalMatrix (K := K) r * Matrix.diagonal (fun i => (c i)⁻¹)

omit [Fintype n] [DecidableEq n] in
theorem reversal_symm (hr : Function.Involutive r) : r.symm = r := by
  ext i
  apply r.injective
  rw [r.apply_symm_apply, hr]

theorem reversalMatrix_sq (hr : Function.Involutive r) :
    reversalMatrix (K := K) r * reversalMatrix (K := K) r = 1 := by
  rw [reversalMatrix, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [Matrix.submatrix_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    hr i, Matrix.one_apply, eq_comm]

theorem form_mul_inverse (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0) :
    formMatrix r c * inverseFormMatrix r c = 1 := by
  calc
    _ = Matrix.diagonal c * (reversalMatrix (K := K) r * reversalMatrix r) *
      Matrix.diagonal (fun i => (c i)⁻¹) := by
        unfold formMatrix inverseFormMatrix
        simp only [mul_assoc]
    _ = 1 := by
      rw [reversalMatrix_sq r hr, mul_one, Matrix.diagonal_mul_diagonal]
      simp [hc]

theorem inverse_mul_form (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0) :
    inverseFormMatrix r c * formMatrix r c = 1 := by
  calc
    _ = reversalMatrix (K := K) r *
      (Matrix.diagonal (fun i => (c i)⁻¹) * Matrix.diagonal c) * reversalMatrix r := by
        unfold formMatrix inverseFormMatrix
        simp only [mul_assoc]
    _ = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      simp only [inv_mul_cancel₀ (hc _), Matrix.diagonal_one, mul_one]
      exact reversalMatrix_sq r hr

theorem form_inverse (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0) :
    (formMatrix r c)⁻¹ = inverseFormMatrix r c :=
  Matrix.inv_eq_left_inv (inverse_mul_form r c hr hc)

/-- The actual adjoint for the constructed anti-diagonal form. -/
def adjoint (X : Matrix n n K) : Matrix n n K :=
  inverseFormMatrix r c * (X.map σ).transpose * formMatrix r c

theorem adjoint_eq_conjugation (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0)
    (X : Matrix n n K) :
    adjoint σ r c X = (formMatrix r c)⁻¹ * (X.map σ).transpose * formMatrix r c := by
  rw [form_inverse r c hr hc]
  rfl

theorem adjoint_reindex (hr : Function.Involutive r) (X : Matrix n n K) :
    adjoint σ r c X =
      (Matrix.diagonal (fun i => (c i)⁻¹) * (X.map σ).transpose *
        Matrix.diagonal c).submatrix r r := by
  calc
    _ = reversalMatrix (K := K) r *
      (Matrix.diagonal (fun i => (c i)⁻¹) * (X.map σ).transpose * Matrix.diagonal c) *
        reversalMatrix r := by
          unfold adjoint inverseFormMatrix formMatrix
          simp only [mul_assoc]
    _ = _ := by
      rw [reversalMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
      rw [reversal_symm r hr]
      rfl

/-- The exact matrix-entry formula for the weighted reversal adjoint. -/
theorem adjoint_apply (hr : Function.Involutive r) (X : Matrix n n K) (i j : n) :
    adjoint σ r c X i j = (c (r i))⁻¹ * σ (X (r j) (r i)) * c (r j) := by
  rw [adjoint_reindex σ r c hr]
  simp [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem form_hermitian (hr : Function.Involutive r)
    (hσc : ∀ i, σ (c i) = c (r i)) :
    ((formMatrix r c).map σ).transpose = formMatrix r c := by
  ext i j
  simp only [formMatrix, reversalMatrix, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.map_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : r i = j
  · subst j
    simp [hr i, hσc (r i)]
  · have h' : r j ≠ i := by
      intro hh
      apply h
      simpa only [hr j] using congrArg r hh.symm
    simp [h, h']

theorem adjoint_mul (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0)
    (X Y : Matrix n n K) :
    adjoint σ r c (X * Y) = adjoint σ r c Y * adjoint σ r c X := by
  have h := form_mul_inverse r c hr hc
  unfold adjoint
  rw [Matrix.map_mul, Matrix.transpose_mul]
  calc
    _ = inverseFormMatrix r c * (Y.map σ).transpose *
      (formMatrix r c * inverseFormMatrix r c) * (X.map σ).transpose * formMatrix r c := by
        rw [h]
        simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem adjoint_involutive (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0)
    (hσ : Function.Involutive σ) (hσc : ∀ i, σ (c i) = c (r i)) :
    Function.Involutive (adjoint σ r c) := by
  intro X
  ext i j
  simp only [adjoint_apply σ r c hr, hr i, hr j, map_mul, map_inv₀, hσc,
    hσ (X i j)]
  field_simp [hc i, hc j, hc (r i), hc (r j)]

theorem adjoint_add (X Y : Matrix n n K) :
    adjoint σ r c (X + Y) = adjoint σ r c X + adjoint σ r c Y := by
  simp [adjoint, Matrix.map_add, Matrix.transpose_add, mul_add, add_mul]

theorem adjoint_smul (hr : Function.Involutive r) (a : K) (X : Matrix n n K) :
    adjoint σ r c (a • X) = σ a • adjoint σ r c X := by
  ext i j
  simp only [adjoint_apply σ r c hr, Matrix.smul_apply, smul_eq_mul, map_mul]
  ring

/-- The original full matrix trace, with no further field trace. -/
theorem trace_adjoint (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0)
    (X : Matrix n n K) : Matrix.trace (adjoint σ r c X) = σ (Matrix.trace X) := by
  unfold adjoint
  rw [Matrix.trace_mul_cycle, form_mul_inverse r c hr hc, one_mul,
    Matrix.trace_transpose, ← AddMonoidHom.map_trace]

theorem trace_covariance (hr : Function.Involutive r) (hc : ∀ i, c i ≠ 0)
    (X Y : Matrix n n K) :
    σ (Matrix.trace (X * Y)) = Matrix.trace (adjoint σ r c Y * adjoint σ r c X) := by
  rw [← adjoint_mul σ r c hr hc, trace_adjoint σ r c hr hc]

/-- Weight reversal and transpose together preserve, rather than reverse,
the original degree. -/
theorem adjoint_mem_grade (hr : Function.Involutive r) (w : n → ℤ)
    (hw : ∀ i, w (r i) = -w i) (d : ℤ) (X : Matrix n n K)
    (hX : X ∈ grade K w d) : adjoint σ r c X ∈ grade K w d := by
  intro i j hij
  rw [adjoint_apply σ r c hr]
  have hji : w (r j) - w (r i) ≠ d := by
    simpa only [hw, neg_sub_neg] using hij
  rw [hX (r j) (r i) hji, map_zero, mul_zero, zero_mul]

end Feit.WeightedReversalHermitianR2
