import Feit.GradedMatrixDatumFrobeniusR3
import Feit.CenteredUnitaryDatumCorrectionR3

/-! The actual centered grading and Jordan operator are fixed by every
coefficient automorphism: all their entries are literally zero or one. -/

namespace Feit.CenteredDatumFrobeniusR3
open GradedMatrixDatumActionR3 GradedMatrixDatumFrobeniusR3
open CenteredJordanSumR2 CenteredUnitaryDatumCorrectionR3

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S]

theorem coefficients_shiftOperator (σ : K ≃+* K) (lengths : S → ℕ) :
    (shiftOperator lengths K).map σ = shiftOperator lengths K := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    simp only [Matrix.map_apply, shiftOperator, Matrix.blockDiagonal'_apply_eq,
      JordanStringMatricesR2.shift, JordanStringMatricesR2.translation]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun r : S => JordanStringMatricesR2.shift K (lengths r)) i j hst,
      map_zero]

theorem coefficients_sourceDatum (σ : K ≃+* K) (lengths : S → ℕ) :
    coefficients σ (sourceDatum K lengths) = sourceDatum K lengths := by
  apply Datum.ext
  · funext a
    exact coefficients_weightProjector σ (weights lengths) a
  · exact coefficients_shiftOperator σ lengths

end Feit.CenteredDatumFrobeniusR3
