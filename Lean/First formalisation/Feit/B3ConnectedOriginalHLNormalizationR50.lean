import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic

/-! Exact positive square-root scalars for the connected B3 principal line.
The three simple lengths are 5,1,1 and all rank-one parameters equal q.
Preferred complex signs remain arbitrary; this calculation does not replace
the original supported-basis or representative dictionaries. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalHLNormalizationR50

variable (q : ℝ) (hq : 0 < q)

include hq in
theorem sqrt_first : Real.sqrt (q * q ^ 5) = q ^ 3 := by
  have h : q * q ^ 5 = (q ^ 3) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs, abs_of_pos (pow_pos hq 3)]

include hq in
theorem sqrt_simple : Real.sqrt (q * q) = q := by
  rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos hq]

include hq in
theorem original_first_signed_scale (epsilon : ℂ) :
    epsilon * (Real.sqrt (q * q ^ 5) : ℂ) = epsilon * (q : ℂ) ^ 3 := by
  rw [sqrt_first q hq, Complex.ofReal_pow]

include hq in
theorem original_simple_signed_scale (epsilon : ℂ) :
    epsilon * (Real.sqrt (q * q) : ℂ) = epsilon * (q : ℂ) := by
  rw [sqrt_simple q hq]

#check sqrt_first
#check sqrt_simple
#check original_first_signed_scale
#check original_simple_signed_scale
end Feit.B3ConnectedOriginalHLNormalizationR50
