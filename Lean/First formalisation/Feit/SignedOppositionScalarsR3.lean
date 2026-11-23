import Feit.SignedHermitianCoefficientRatiosR3

/-! Actual norm corrections for an opposition commuting with the signed
unitary Frobenius. The square of each source coefficient lies in the base
field; finite-field norm surjectivity supplies every required scalar. -/

noncomputable section
namespace Feit.SignedOppositionScalarsR3
open QuadraticFiniteFieldTraceOneR2 SignedHermitianStringCoefficientsR2
open SignedHermitianCoefficientRatiosR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

theorem lengthCoefficient_sq_fixed (d : ℕ) :
    sigma F K hquad (lengthCoefficient F K hquad d ^ 2) =
      lengthCoefficient F K hquad d ^ 2 := by
  by_cases hd : Even d
  · rw [lengthCoefficient, if_pos hd, map_pow, skewCoefficient_sigma]
    ring
  · rw [lengthCoefficient, if_neg hd, one_pow, map_one]

theorem entryCoefficient_sq (d : ℕ) (i : Fin d) :
    entryCoefficient F K hquad d i ^ 2 = lengthCoefficient F K hquad d ^ 2 := by
  rw [entryCoefficient, mul_pow, ← pow_mul, Nat.mul_comm i.val 2, pow_mul]
  simp

def scale (d : ℕ) : Kˣ :=
  (exists_norm_unit F K hquad ((lengthCoefficient F K hquad d ^ 2)⁻¹)
    (inv_ne_zero (pow_ne_zero _ (lengthCoefficient_ne_zero F K hquad d)))
    (by rw [map_inv₀, lengthCoefficient_sq_fixed])).choose

theorem scale_norm (d : ℕ) :
    sigma F K hquad (scale F K hquad d : K) * (scale F K hquad d : K) =
      (lengthCoefficient F K hquad d ^ 2)⁻¹ :=
  (exists_norm_unit F K hquad ((lengthCoefficient F K hquad d ^ 2)⁻¹)
    (inv_ne_zero (pow_ne_zero _ (lengthCoefficient_ne_zero F K hquad d)))
    (by rw [map_inv₀, lengthCoefficient_sq_fixed])).choose_spec

theorem scale_norm_entry (d : ℕ) (i : Fin d) :
    sigma F K hquad (scale F K hquad d : K) * (scale F K hquad d : K) *
      entryCoefficient F K hquad d i ^ 2 = 1 := by
  rw [scale_norm, entryCoefficient_sq,
    inv_mul_cancel₀ (pow_ne_zero _ (lengthCoefficient_ne_zero F K hquad d))]

end Feit.SignedOppositionScalarsR3
