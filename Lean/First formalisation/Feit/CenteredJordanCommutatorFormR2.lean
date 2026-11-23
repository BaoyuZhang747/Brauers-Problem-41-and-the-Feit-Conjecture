import Feit.CenteredJordanSumR2
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! The actual alternating, nondegenerate commutator trace form on degree one
for a finite sum of centered Jordan strings. Injectivity of the commutator map
and perfect trace pairing are proved dependencies, not input hypotheses.
The full matrix trace is used in every characteristic, including two. -/

noncomputable section
namespace Feit.CenteredJordanSumR2

open MatrixWeightTracePairingR2

variable {S : Type*} (lengths : S → ℕ) (K : Type*)
  [Field K] [Fintype S] [DecidableEq S]

/-- The form is initially the actual opposite-grade trace pairing after
the actual commutator map. Its source formula is proved below. -/
def commutatorForm : LinearMap.BilinForm K (grade K (weights lengths) 1) :=
  (oppositePairing K (weights lengths) (-1)).comp (adShift lengths K)

theorem commutatorForm_eq_trace_ad
    (x y : grade K (weights lengths) 1) :
    commutatorForm lengths K x y =
      Matrix.trace ((shiftOperator lengths K * x.val - x.val * shiftOperator lengths K) *
        y.val) := rfl

/-- Literal equality with the manuscript's full matrix trace `tr(D[X,Y])`. -/
theorem commutatorForm_apply (x y : grade K (weights lengths) 1) :
    commutatorForm lengths K x y =
      Matrix.trace (shiftOperator lengths K * (x.val * y.val - y.val * x.val)) := by
  rw [commutatorForm_eq_trace_ad, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm x.val (shiftOperator lengths K * y.val),
      Matrix.mul_assoc]

/-- Alternation follows from `[X,X]=0`, with no division by two. -/
theorem commutatorForm_isAlt : (commutatorForm lengths K).IsAlt := by
  intro x
  simp only [commutatorForm_apply, sub_self, mul_zero, Matrix.trace_zero]

theorem commutatorForm_separatingLeft : (commutatorForm lengths K).SeparatingLeft := by
  intro x hx
  apply (adShift_eq_zero_iff lengths K x).mp
  apply Subtype.ext
  apply eq_zero_of_trace_mul_opposite (weights lengths) (-1) (adShift lengths K x).val
    (adShift lengths K x).property
  intro y hy
  exact hx ⟨y, by simpa only [neg_neg] using hy⟩

/-- Both radicals vanish for the literal constructed commutator form. -/
theorem commutatorForm_nondegenerate : (commutatorForm lengths K).Nondegenerate := by
  refine ⟨commutatorForm_separatingLeft lengths K, ?_⟩
  intro y hy
  apply commutatorForm_separatingLeft lengths K y
  intro x
  rw [← (commutatorForm_isAlt lengths K).neg_eq x y, hy x, neg_zero]

/-- The same form supplies an actual isomorphism with the degree-one dual. -/
def commutatorDualEquiv :
    grade K (weights lengths) 1 ≃ₗ[K] Module.Dual K (grade K (weights lengths) 1) :=
  (commutatorForm lengths K).toDual (commutatorForm_nondegenerate lengths K)

@[simp] theorem commutatorDualEquiv_apply (x y : grade K (weights lengths) 1) :
    commutatorDualEquiv lengths K x y =
      Matrix.trace (shiftOperator lengths K * (x.val * y.val - y.val * x.val)) :=
  commutatorForm_apply lengths K x y

end Feit.CenteredJordanSumR2
