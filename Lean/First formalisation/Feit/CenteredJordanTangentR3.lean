import Feit.CenteredJordanSumR2

/-! The actual degree-zero tangent action at the positive centered nilpotent.
Trace duality and the proved positive-degree centralizer calculation imply
surjectivity onto degree two, in every characteristic and for arbitrary finite
Jordan strings. This is a linear tangent statement, not a formalized theorem
about Zariski density or an identification with a published GGGR. -/

noncomputable section
namespace Feit.CenteredJordanTangentR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
    (lengths : S → ℕ)

def positive : Matrix (Index lengths) (Index lengths) K :=
  -(shiftOperator lengths K).transpose

theorem positive_grade : positive (K:=K) lengths ∈ grade K (weights lengths) 2 := by
  apply Submodule.neg_mem
  simpa only [neg_neg] using transpose_mem_grade (weights lengths) (-2)
    (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)

theorem negative_centralizer_eq_zero (a : ℤ) (ha : a < 0)
    (Y : Matrix (Index lengths) (Index lengths) K)
    (hc : positive lengths * Y = Y * positive lengths)
    (hg : Y ∈ grade K (weights lengths) a) : Y = 0 := by
  have ht := congrArg Matrix.transpose hc
  simp only [positive, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_transpose, mul_neg, neg_mul] at ht
  have hz := positive_degree_centralizer_eq_zero lengths K (-a) (by omega)
    Y.transpose (neg_injective ht).symm (transpose_mem_grade (weights lengths) a Y hg)
  simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose hz

/-- The differential of conjugation, with the actual matrix commutator. -/
def adPositive : grade K (weights lengths) 0 →ₗ[K] grade K (weights lengths) 2 where
  toFun X := ⟨positive lengths * X.val - X.val * positive lengths, by
    apply Submodule.sub_mem
    · simpa using mul_mem_grade (weights lengths) 2 0 _ _
        (positive_grade lengths) X.property
    · simpa using mul_mem_grade (weights lengths) 0 2 _ _
        X.property (positive_grade lengths)⟩
  map_add' X Y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, mul_add, add_mul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    simp [smul_sub]

@[simp] theorem adPositive_apply (X : grade K (weights lengths) 0) :
    (adPositive (K:=K) lengths X).val =
      positive lengths * X.val - X.val * positive lengths := rfl

theorem trace_adjoint (Y X : Matrix (Index lengths) (Index lengths) K) :
    Matrix.trace ((Y * positive lengths - positive lengths * Y) * X) =
      Matrix.trace (Y * (positive lengths * X - X * positive lengths)) := by
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm (positive lengths) (Y * X),
      Matrix.mul_assoc]

/-- No nonzero opposite-grade covector annihilates the actual tangent image. -/
theorem tangent_annihilator_eq_zero
    (Y : Matrix (Index lengths) (Index lengths) K)
    (hg : Y ∈ grade K (weights lengths) (-2))
    (ht : ∀ X : grade K (weights lengths) 0,
      Matrix.trace (Y * (adPositive lengths X).val) = 0) : Y = 0 := by
  have hgrade : Y * positive lengths - positive lengths * Y ∈
      grade K (weights lengths) 0 := by
    apply Submodule.sub_mem
    · simpa using mul_mem_grade (weights lengths) (-2) 2 _ _ hg (positive_grade lengths)
    · simpa using mul_mem_grade (weights lengths) 2 (-2) _ _ (positive_grade lengths) hg
  have hc : Y * positive lengths - positive lengths * Y = 0 := by
    apply eq_zero_of_trace_mul_opposite (weights lengths) 0 _ hgrade
    intro X hX
    rw [trace_adjoint]
    exact ht ⟨X, by simpa only [neg_zero] using hX⟩
  exact negative_centralizer_eq_zero lengths (-2) (by decide) Y
    (sub_eq_zero.mp hc).symm hg

end Feit.CenteredJordanTangentR3
