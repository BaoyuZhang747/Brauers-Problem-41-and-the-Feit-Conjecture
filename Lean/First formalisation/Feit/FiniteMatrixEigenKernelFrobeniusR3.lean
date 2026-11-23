import Feit.MatrixEigenKernelCoefficientsR3
import Feit.FiniteFieldFixedMatricesR3

/-! Generalized eigen-kernel profiles of actual finite-field matrices are
constant along the genuine q-power Frobenius orbits in an algebraic
extension. The coefficient fixedness is derived from the finite field. -/

noncomputable section
namespace Feit.FiniteMatrixEigenKernelFrobeniusR3
open MatrixEigenKernelCoefficientsR3 FiniteFieldFixedMatricesR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L]
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem embedded_matrix_fixed (M : Matrix I I F) :
    (M.map (algebraMap F L)).map (qFrobeniusEquiv F L) = M.map (algebraMap F L) := by
  letI : Fintype F := Fintype.ofFinite F
  ext i j
  change qFrobeniusEquiv F L (algebraMap F L (M i j)) = algebraMap F L (M i j)
  rw [qFrobeniusEquiv_apply, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem profile_frobenius (M : Matrix I I F) (a : L) (k : ℕ) :
    profile (M.map (algebraMap F L)) (a ^ Nat.card F) k =
      profile (M.map (algebraMap F L)) a k := by
  simpa only [qFrobeniusEquiv_apply] using
    profile_fixed (qFrobeniusEquiv F L) (M.map (algebraMap F L))
      (embedded_matrix_fixed F L M) a k

theorem profile_frobenius_power (M : Matrix I I F) (a : L) (k r : ℕ) :
    profile (M.map (algebraMap F L)) (a ^ (Nat.card F ^ r)) k =
      profile (M.map (algebraMap F L)) a k := by
  induction r with
  | zero => simp only [pow_zero, pow_one]
  | succ r ih => rw [pow_succ, pow_mul, profile_frobenius F L M, ih]

end Feit.FiniteMatrixEigenKernelFrobeniusR3
