import Feit.WeightedReversalHermitianR2

/-! The actual weighted Hermitian adjoint restricted to each genuine weight
grade. It is F-linear, semilinear over K, and involutive, with the original
matrix trace as pairing. These are the concrete inputs needed for descent.
-/

noncomputable section
namespace Feit.WeightedHermitianGradeR2
open WeightedReversalHermitianR2 MatrixWeightTracePairingR2

variable {F K n : Type*} [Field F] [Field K] [Algebra F K]
  [Fintype n] [DecidableEq n] (σ : K ≃ₐ[F] K) (r : Equiv.Perm n)
  (c : n → K) (hr : Function.Involutive r)

/-- The adjoint as an actual linear map over the fixed coefficient field. -/
def adjointLinear : Matrix n n K →ₗ[F] Matrix n n K where
  toFun := adjoint σ r c
  map_add' := adjoint_add σ r c
  map_smul' a X := by
    ext i j
    simp only [adjoint_apply σ r c hr, Matrix.smul_apply, RingHom.id_apply]
    change (c (r i))⁻¹ * σ (a • X (r j) (r i)) * c (r j) =
      a • ((c (r i))⁻¹ * σ (X (r j) (r i)) * c (r j))
    have hs : σ (a • X (r j) (r i)) = a • σ (X (r j) (r i)) :=
      σ.toLinearEquiv.map_smul a _
    rw [hs]
    simp only [mul_smul_comm, smul_mul_assoc]

variable (w : n → ℤ) (hw : ∀ i, w (r i) = -w i) (d : ℤ)

/-- Literal restriction to the same degree; preservation was proved from
weight reversal and the actual anti-diagonal adjoint formula. -/
def gradeAdjoint : grade K w d →ₗ[F] grade K w d where
  toFun X := ⟨adjoint σ r c X.val, adjoint_mem_grade σ r c hr w hw d X.val X.property⟩
  map_add' X Y := Subtype.ext (adjoint_add σ r c X.val Y.val)
  map_smul' a X := Subtype.ext ((adjointLinear σ r c hr).map_smul a X.val)

@[simp] theorem gradeAdjoint_apply (X : grade K w d) :
    (gradeAdjoint σ r c hr w hw d X).val = adjoint σ r c X.val := rfl

theorem gradeAdjoint_involutive (hc : ∀ i, c i ≠ 0)
    (hσ : Function.Involutive σ) (hσc : ∀ i, σ (c i) = c (r i)) :
    Function.Involutive (gradeAdjoint σ r c hr w hw d) := by
  intro X
  apply Subtype.ext
  exact adjoint_involutive σ r c hr hc hσ hσc X.val

theorem gradeAdjoint_semilinear (a : K) (X : grade K w d) :
    gradeAdjoint σ r c hr w hw d (a • X) =
      σ a • gradeAdjoint σ r c hr w hw d X :=
  Subtype.ext (adjoint_smul σ r c hr a X.val)

/-- Covariance of the actual opposite-grade matrix trace. -/
theorem grade_trace_covariance (hc : ∀ i, c i ≠ 0)
    (X : grade K w d) (Y : grade K w (-d)) :
    σ (Matrix.trace (X.val * Y.val)) =
      Matrix.trace ((gradeAdjoint σ r c hr w hw d X).val *
        (gradeAdjoint σ r c hr w hw (-d) Y).val) := by
  calc
    _ = Matrix.trace (adjoint σ r c Y.val * adjoint σ r c X.val) :=
      trace_covariance σ r c hr hc X.val Y.val
    _ = _ := Matrix.trace_mul_comm _ _

include hr in
/-- For two actual skew Hermitian matrices the original trace is fixed by
the coefficient involution. No field trace is applied to its value. -/
theorem skew_trace_fixed (hc : ∀ i, c i ≠ 0) (X Y : Matrix n n K)
    (hX : adjoint σ r c X = -X) (hY : adjoint σ r c Y = -Y) :
    σ (Matrix.trace (X * Y)) = Matrix.trace (X * Y) := by
  rw [trace_covariance σ r c hr hc, hX, hY, neg_mul_neg, Matrix.trace_mul_comm]

end Feit.WeightedHermitianGradeR2
