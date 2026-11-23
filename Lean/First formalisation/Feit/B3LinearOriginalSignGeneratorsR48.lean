import Feit.B3LinearSignProjectorsR46
import Feit.MatrixProductConstituentRangesR2

/-! One signed pair in the original selected matrix block generates its
identity. This is the exact sign_sum and matrix-unit identity needed for
the six original ranges to exhaust the induced representation. No sign
involution, primitivity, irreducibility or census outcome is assumed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSignGeneratorsR48
open B3LinearSignProjectorsR46 StandardMatrixProductCornerR2

variable {A n : Type*} [Ring A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
  (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n) (c : A)

theorem original_sign_pair_sum :
    originalProjector eta i c + originalProjector eta i (-c) = eta (diagonalUnit i) :=
  sign_sum (eta (diagonalUnit i)) c

theorem matrix_unit_sign_compress (j : n) :
    eta (Matrix.single j i 1) *
      (originalProjector eta i c + originalProjector eta i (-c)) *
      eta (Matrix.single i j 1) = eta (diagonalUnit j) := by
  rw [original_sign_pair_sum, ← map_mul, ← map_mul]
  congr 1
  simp [diagonalUnit]

theorem original_sign_pair_generates_one :
    (∑ j : n, eta (Matrix.single j i 1) *
      (originalProjector eta i c + originalProjector eta i (-c)) *
      eta (Matrix.single i j 1)) = 1 := by
  simp_rw [matrix_unit_sign_compress]
  have hsum : (∑ j : n, diagonalUnit (K := ℂ) j) = 1 := by
    simpa only [diagonalUnit] using (Matrix.sum_single_one (m := n) (α := ℂ))
  rw [← map_sum, hsum, map_one]

theorem original_two_sign_generators :
    (∑ j : n,
      (eta (Matrix.single j i 1) * originalProjector eta i c * eta (Matrix.single i j 1) +
       eta (Matrix.single j i 1) * originalProjector eta i (-c) * eta (Matrix.single i j 1))) = 1 := by
  simpa only [mul_add, add_mul] using original_sign_pair_generates_one eta i c

end Feit.B3LinearOriginalSignGeneratorsR48
