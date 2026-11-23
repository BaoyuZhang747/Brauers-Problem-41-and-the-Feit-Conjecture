import Feit.MatrixProductSimpleActionR27
import Mathlib.LinearAlgebra.Trace

/-! The trace of an arbitrary finite-dimensional action of a finite product of
matrix algebras. Multiplicities are dimensions of actual diagonal ranges;
neither a decomposition nor simplicity of the action is an input. -/
noncomputable section
open scoped BigOperators Matrix
namespace Feit.MatrixProductActionTraceR27
open StandardMatrixProductCornerR2 MatrixProductConstituentRangesR2
  MatrixProductSimpleActionR27

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ρ : MatrixProduct (K := K) n →ₐ[K] Module.End K V)

/-- The multiplicity is the dimension of a prescribed diagonal projector range. -/
def multiplicity (j₀ : ∀ i, n i) (i : I) : ℕ :=
  Module.finrank K (LinearMap.range (ρ (matrixUnit n i (j₀ i) (j₀ i))))

theorem trace_matrixUnit_offDiagonal (i : I) (a b : n i) (hab : a ≠ b) :
    LinearMap.trace K V (ρ (matrixUnit n i a b)) = 0 := by
  have h := LinearMap.trace_mul_comm K
    (ρ (matrixUnit n i a a)) (ρ (matrixUnit n i a b))
  simpa only [← map_mul, matrixUnit_mul_same, if_pos rfl, ite_true, if_neg hab.symm,
    map_zero] using h

theorem trace_matrixUnit_diagonal (j₀ : ∀ i, n i) (i : I) (a : n i) :
    LinearMap.trace K V (ρ (matrixUnit n i a a)) =
      (multiplicity n ρ j₀ i : K) := by
  have h := LinearMap.trace_mul_comm K
    (ρ (matrixUnit n i a (j₀ i))) (ρ (matrixUnit n i (j₀ i) a))
  have hdiag : LinearMap.trace K V (ρ (matrixUnit n i a a)) =
      LinearMap.trace K V (ρ (matrixUnit n i (j₀ i) (j₀ i))) := by
    simpa only [← map_mul, matrixUnit_mul_same, if_pos rfl, ite_true] using h
  have hp : IsIdempotentElem (ρ (matrixUnit n i (j₀ i) (j₀ i))) := by
    change ρ (matrixUnit n i (j₀ i) (j₀ i)) *
      ρ (matrixUnit n i (j₀ i) (j₀ i)) = ρ (matrixUnit n i (j₀ i) (j₀ i))
    rw [← map_mul, matrixUnit_mul_same, if_pos rfl]
  exact hdiag.trans (LinearMap.IsProj.trace
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hp))

private theorem trace_mul_diagonal (j₀ : ∀ i, n i)
    (A : MatrixProduct (K := K) n) (i : I) (a : n i) :
    LinearMap.trace K V (ρ (A * matrixUnit n i a a)) =
      A i a a * (multiplicity n ρ j₀ i : K) := by
  rw [mul_matrixUnit]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [trace_matrixUnit_diagonal n ρ j₀]
  · intro b _ hba
    rw [trace_matrixUnit_offDiagonal n ρ i b a hba, mul_zero]
  · simp

theorem trace_eq_sum (j₀ : ∀ i, n i) (A : MatrixProduct (K := K) n) :
    LinearMap.trace K V (ρ A) =
      ∑ i, (multiplicity n ρ j₀ i : K) * Matrix.trace (A i) := by
  have hsum : (∑ i, ∑ a : n i, matrixUnit (K := K) n i a a) = 1 := by
    simpa only [matrixUnit, standardIdempotent, diagonalUnit] using
      (sum_standardIdempotent (K := K) n)
  calc
    LinearMap.trace K V (ρ A) =
        LinearMap.trace K V (ρ (A * ∑ i, ∑ a : n i, matrixUnit n i a a)) := by
          rw [hsum, mul_one]
    _ = ∑ i, ∑ a : n i, LinearMap.trace K V (ρ (A * matrixUnit n i a a)) := by
          simp only [Finset.mul_sum, map_sum]
    _ = ∑ i, (multiplicity n ρ j₀ i : K) * Matrix.trace (A i) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [trace_mul_diagonal n ρ j₀, Matrix.trace, Matrix.diag_apply]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          exact mul_comm _ _

theorem finrank_eq_sum [CharZero K] (j₀ : ∀ i, n i) :
    Module.finrank K V = ∑ i, multiplicity n ρ j₀ i * Fintype.card (n i) := by
  apply Nat.cast_injective (R := K)
  have h := trace_eq_sum n ρ j₀ (1 : MatrixProduct (K := K) n)
  simpa only [map_one, LinearMap.trace_one, Pi.one_apply, Matrix.trace_one,
    Nat.cast_sum, Nat.cast_mul] using h

end Feit.MatrixProductActionTraceR27
