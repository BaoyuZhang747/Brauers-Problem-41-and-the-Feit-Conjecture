import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! Scalar normalization of the fixed cohomological family in Corollary 4.13.
The elements p and r belong to the prescribed fixed coefficient field.
Integral shifts may be negative. No cohomological or extension input is added. -/
namespace Feit.CuspidalCohomologyScalarNormalizationR29

set_option Elab.async false

variable {K Ω : Type*} [Field K] [Field Ω]

/-- The same root normalizes every full eigenvalue representative. -/
theorem normalized_scalar_pow (e : K →+* Ω) (p r xi b q : K) (alpha : Ω)
    (f : ℕ) (j : ℤ) (halpha : alpha ^ f = e xi)
    (hb : b = xi * r ^ f) (hq : q = p ^ f) :
    (e r * alpha * (e p) ^ j) ^ f = e (b * q ^ j) := by
  have hcomm : ((e p) ^ j) ^ f = ((e p) ^ f) ^ j := by
    simpa only [zpow_natCast] using zpow_comm (e p) j (f : ℤ)
  calc
    (e r * alpha * (e p) ^ j) ^ f =
        ((e r) ^ f * alpha ^ f) * ((e p) ^ j) ^ f := by
      rw [mul_pow, mul_pow]
    _ = ((e r) ^ f * e xi) * ((e p) ^ f) ^ j := by rw [halpha, hcomm]
    _ = e (b * q ^ j) := by
      simp only [hb, hq, map_mul, map_pow, map_zpow₀]
      ac_rfl

/-- The normalization is invertible when its three factors are nonzero. -/
theorem normalized_scalar_ne_zero (e : K →+* Ω) (p r : K) (alpha : Ω) (j : ℤ)
    (hp : p ≠ 0) (hr : r ≠ 0) (halpha : alpha ≠ 0) :
    e r * alpha * (e p) ^ j ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero e).2 hr) halpha)
    (zpow_ne_zero j ((map_ne_zero e).2 hp))

/-- Fixed coefficient factors leave precisely the prescribed root ratio. -/
theorem normalized_scalar_ratio (e : K →+* Ω) (p r : K) (alpha : Ω) (j : ℤ)
    (hp : p ≠ 0) (hr : r ≠ 0) (sigma : Ω ≃+* Ω)
    (hfix : ∀ x : K, sigma (e x) = e x) :
    sigma (e r * alpha * (e p) ^ j) / (e r * alpha * (e p) ^ j) =
      sigma alpha / alpha := by
  rw [map_mul, map_mul, map_zpow₀, hfix r, hfix p]
  calc
    (e r * sigma alpha * (e p) ^ j) / (e r * alpha * (e p) ^ j) =
        (e r * sigma alpha) / (e r * alpha) :=
      mul_div_mul_right _ _ (zpow_ne_zero j ((map_ne_zero e).2 hp))
    _ = sigma alpha / alpha := mul_div_mul_left _ _ ((map_ne_zero e).2 hr)

#check normalized_scalar_pow
#check normalized_scalar_ne_zero
#check normalized_scalar_ratio

end Feit.CuspidalCohomologyScalarNormalizationR29
