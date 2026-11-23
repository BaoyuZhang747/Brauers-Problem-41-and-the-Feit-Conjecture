import Feit.TypeA4GeneratorDeterminantR13
import Feit.QuadraticMatrixDeterminantR13

/-! The literal quotient quadratic relation determines a bounded exponent
for the determinant of the actual A4 longest-word square. No component,
surjectivity, positivity or nonempty matrix-index premise is required. -/
noncomputable section
namespace Feit.TypeA4QuadraticDeterminantR13
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem mapped_quadratic (q : ℚ)
    (rho : TypeA ℚ 5 q →ₐ[ℚ] Matrix I I ℚ) (i : Fin 4) :
    (rho (simple q i) - q • 1) * (rho (simple q i) + 1) = 0 := by
  have h := congrArg rho (quadratic ℚ (CoxeterMatrix.A 4) (fun _ => q) i)
  simpa only [simple, map_mul, map_sub, map_add, map_smul, map_one, map_zero,
    AlgHom.commutes, _root_.Algebra.algebraMap_eq_smul_one] using h

theorem exists_det_delta_sq_exponent (q : ℚ) (hq : q ≠ 0)
    (rho : TypeA ℚ 5 q →ₐ[ℚ] Matrix I I ℚ) :
    ∃ a ≤ Fintype.card I, Matrix.det (rho (delta q ^ 2)) = q ^ (20 * a) := by
  obtain ⟨a, ha, hdet⟩ := QuadraticMatrixDeterminantR13.rational_det_eq_of_quadratic
    (rho (simple q 0)) q (mapped_quadratic q rho 0)
  have hs : ((-1 : ℚ) ^ (Fintype.card I - a)) ^ 20 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  refine ⟨a, ha, ?_⟩
  calc
    Matrix.det (rho (delta q ^ 2)) = Matrix.det (rho (simple q 0)) ^ 20 :=
      TypeA4GeneratorDeterminantR13.det_delta_sq q hq rho
    _ = ((-1 : ℚ) ^ (Fintype.card I - a) * q ^ a) ^ 20 :=
      congrArg (fun x : ℚ => x ^ 20) hdet
    _ = q ^ (20 * a) := by
      rw [mul_pow, hs, one_mul, ← pow_mul, Nat.mul_comm]

end Feit.TypeA4QuadraticDeterminantR13
