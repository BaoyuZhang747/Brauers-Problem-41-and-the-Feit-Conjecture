import Feit.G2CoxeterUniformScalarNormalizationR29

/-! The two scalar normalizations in the seven F4 Coxeter rows.
The four nonreal rows use the rational factor 2^(f+1). The three B2 rows
use the SAME square root of 2 in K8. The prescribed alpha is unchanged;
all coefficient-ratio facts are reused from the accepted generic fixed-factor
normalization. No cohomology or character response is an input here. -/
noncomputable section
namespace Feit.F4CoxeterScalarNormalizationR30
open G2CoxeterUniformScalarNormalizationR29

variable {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]

/-- The power calculation for a fixed coefficient factor r^j. -/
theorem fixed_factor_power (f j : ℕ) (r xi : Kˣ) (alpha : Ωˣ)
    (halpha : alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom (xi ^ (f + 1))) :
    normalizingScalar f (r ^ j) alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom
        ((xi * ((r ^ 2) ^ f) ^ j) ^ (f + 1)) := by
  have hp : ((r ^ j) ^ (f + 1)) ^ (2 * f) =
      (((r ^ 2) ^ f) ^ j) ^ (f + 1) := by
    simp only [← pow_mul]
    congr 1
    ac_rfl
  change ((Units.map (algebraMap K Ω).toMonoidHom (r ^ j)) ^ (f + 1) * alpha) ^
    (2 * f) = _
  rw [mul_pow, ← map_pow, ← map_pow, hp, halpha, ← map_mul]
  congr 1
  rw [mul_pow]
  exact mul_comm _ _

/-- The four nonreal rows: j=2 needs only the rational coefficient 2. -/
theorem rational_factor_power (f : ℕ) (xi : Kˣ) (alpha : Ωˣ)
    (halpha : alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom (xi ^ (f + 1))) :
    normalizingScalar f (Units.mk0 (2 : K) (by norm_num)) alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom
        ((xi * (Units.mk0 (2 : K) (by norm_num) ^ f) ^ 2) ^ (f + 1)) := by
  have h := fixed_factor_power f 1 (Units.mk0 (2 : K) (by norm_num)) xi alpha halpha
  have hp : ((Units.mk0 (2 : K) (by norm_num)) ^ 2) ^ f =
      (Units.mk0 (2 : K) (by norm_num) ^ f) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 f]
  simpa only [pow_one, hp] using h

/-- The three B2 rows: use the original sqrt(2), with j=1,2,3 respectively. -/
theorem square_root_factor_power (f j : ℕ) (r xi : Kˣ) (alpha : Ωˣ)
    (hr : (r : K) ^ 2 = 2)
    (halpha : alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom (xi ^ (f + 1))) :
    normalizingScalar f (r ^ j) alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom
        ((xi * (Units.mk0 (2 : K) (by norm_num) ^ f) ^ j) ^ (f + 1)) := by
  have hu : r ^ 2 = Units.mk0 (2 : K) (by norm_num) := Units.ext hr
  simpa only [hu] using fixed_factor_power f j r xi alpha halpha

end Feit.F4CoxeterScalarNormalizationR30
