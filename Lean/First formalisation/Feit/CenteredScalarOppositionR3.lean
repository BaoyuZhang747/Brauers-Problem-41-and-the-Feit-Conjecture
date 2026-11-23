import Feit.CenteredJordanSumR2

/-! A literal negative-transpose opposition conjugated by a block-scalar
diagonal matrix. All linearity, involution, Lie-bracket and grade identities
are proved on actual matrices. Frobenius compatibility is a separate result. -/

noncomputable section
namespace Feit.CenteredScalarOppositionR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (b : S → Kˣ)

def opposition (X : Matrix (Index lengths) (Index lengths) K) :
    Matrix (Index lengths) (Index lengths) K :=
  fun i j => -(b i.1 : K) * X j i * (b j.1 : K)⁻¹

theorem opposition_add (X Y : Matrix (Index lengths) (Index lengths) K) :
    opposition lengths b (X + Y) = opposition lengths b X + opposition lengths b Y := by
  ext i j
  simp [opposition, mul_add, add_mul]

theorem opposition_smul (a : K) (X : Matrix (Index lengths) (Index lengths) K) :
    opposition lengths b (a • X) = a • opposition lengths b X := by
  ext i j
  simp only [opposition, Matrix.smul_apply, smul_eq_mul]
  ring

theorem opposition_involutive : Function.Involutive (opposition lengths b) := by
  intro X
  ext i j
  dsimp [opposition]
  field_simp

def linearEquiv : Matrix (Index lengths) (Index lengths) K ≃ₗ[K]
    Matrix (Index lengths) (Index lengths) K where
  toFun := opposition lengths b
  invFun := opposition lengths b
  left_inv := opposition_involutive lengths b
  right_inv := opposition_involutive lengths b
  map_add' := opposition_add lengths b
  map_smul' := opposition_smul lengths b

theorem opposition_mul (X Y : Matrix (Index lengths) (Index lengths) K) :
    opposition lengths b (X * Y) = -(opposition lengths b Y * opposition lengths b X) := by
  ext i j
  simp only [opposition, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    Matrix.neg_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  field_simp

theorem opposition_sub (X Y : Matrix (Index lengths) (Index lengths) K) :
    opposition lengths b (X - Y) = opposition lengths b X - opposition lengths b Y :=
  (linearEquiv lengths b).map_sub X Y

theorem opposition_lie (X Y : Matrix (Index lengths) (Index lengths) K) :
    opposition lengths b (X * Y - Y * X) =
      opposition lengths b X * opposition lengths b Y - opposition lengths b Y * opposition lengths b X := by
  rw [opposition_sub, opposition_mul, opposition_mul]
  abel

theorem opposition_mem_grade (a : ℤ) (X : Matrix (Index lengths) (Index lengths) K)
    (hX : X ∈ grade K (weights lengths) a) :
    opposition lengths b X ∈ grade K (weights lengths) (-a) := by
  intro i j hij
  have hji : weights lengths j - weights lengths i ≠ a := by omega
  simp only [opposition, hX j i hji, mul_zero, zero_mul]

theorem opposition_positive_shift :
    opposition lengths b (-(shiftOperator lengths K).transpose) = shiftOperator lengths K := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases h : s = t
  · subst t
    simp only [opposition, Matrix.neg_apply, Matrix.transpose_apply,
      shiftOperator, Matrix.blockDiagonal'_apply_eq]
    field_simp
  · simp [opposition, shiftOperator, Matrix.blockDiagonal'_apply, h, Ne.symm h]

theorem trace_opposition (X : Matrix (Index lengths) (Index lengths) K) :
    Matrix.trace (opposition lengths b X) = -Matrix.trace X := by
  classical
  simp only [Matrix.trace, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -(b i.1 : K) * X i i * (b i.1 : K)⁻¹ = -X i i
  field_simp

theorem trace_pairing (X Y : Matrix (Index lengths) (Index lengths) K) :
    Matrix.trace (opposition lengths b X * opposition lengths b Y) = Matrix.trace (X * Y) := by
  have h := congrArg Matrix.trace (opposition_mul lengths b Y X)
  rw [trace_opposition, Matrix.trace_neg] at h
  exact (neg_injective h).symm.trans (Matrix.trace_mul_comm Y X)

end Feit.CenteredScalarOppositionR3
