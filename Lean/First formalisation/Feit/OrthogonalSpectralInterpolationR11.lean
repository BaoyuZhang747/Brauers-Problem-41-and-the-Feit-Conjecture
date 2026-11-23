import Feit.OrthogonalPolynomialEvaluationR11
import Feit.ZeroConstantInterpolationR11

/-! The explicit zero-constant interpolation polynomial isolates the selected
orthogonal idempotent even when the family does not sum to one. -/
noncomputable section
namespace Feit.OrthogonalSpectralInterpolationR11
open Polynomial OrthogonalPolynomialEvaluationR11 ZeroConstantInterpolationR11
variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Fintype I] [DecidableEq I]

theorem selector_aeval (lambda : I → K) (e : I → A)
    (he : ∀ i j, e i * e j = if i = j then e i else 0)
    (hinj : Function.Injective lambda) (hne : ∀ i, lambda i ≠ 0) (i : I) :
    aeval (spectralSum lambda e) (selector lambda i) = e i := by
  rw [aeval_of_constant_zero lambda e he _ (by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact selector_eval_zero lambda i)]
  simp_rw [selector_eval lambda hinj hne]
  simp

end Feit.OrthogonalSpectralInterpolationR11
