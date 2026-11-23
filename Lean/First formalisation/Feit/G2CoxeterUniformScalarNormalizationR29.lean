import Feit.CuspidalCohomologyScalarNormalizationR29
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-! The same root normalizes the original G2 Coxeter operator for every f.
The original application takes r=2*zeta3+1 in Q(zeta3), whose square is -3.
Only this already proved square identity is needed; no parity branch, new
cohomology input, replacement alpha or prescribed return is assumed. -/
namespace Feit.G2CoxeterUniformScalarNormalizationR29

set_option Elab.async false

variable {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]

/-- The fixed coefficient factor and the literal prescribed root. -/
def normalizingScalar (f : ℕ) (r : Kˣ) (alpha : Ωˣ) : Ωˣ :=
  (Units.map (algebraMap K Ω).toMonoidHom r) ^ (f + 1) * alpha

/-- The sign disappears because f*(f+1) is even, for every f. -/
theorem normalizingScalar_pow (f : ℕ) (r xi : Kˣ) (alpha : Ωˣ)
    (hr : (r : K) ^ 2 = -3)
    (halpha : alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom (xi ^ (f + 1))) :
    normalizingScalar f r alpha ^ (2 * f) =
      Units.map (algebraMap K Ω).toMonoidHom
        ((xi * Units.mk0 (3 : K) (by norm_num) ^ f) ^ (f + 1)) := by
  apply Units.ext
  have hr' : (algebraMap K Ω (r : K)) ^ 2 = -(3 : Ω) := by
    rw [← map_pow, hr, map_neg, map_ofNat]
  have ha : (alpha : Ω) ^ (2 * f) = algebraMap K Ω ((xi : K) ^ (f + 1)) :=
    congrArg Units.val halpha
  have hp : ((algebraMap K Ω (r : K)) ^ (f + 1)) ^ (2 * f) =
      (3 : Ω) ^ (f * (f + 1)) := by
    calc
      _ = (algebraMap K Ω (r : K)) ^ ((f + 1) * (2 * f)) := (pow_mul _ _ _).symm
      _ = (algebraMap K Ω (r : K)) ^ (2 * (f * (f + 1))) := by
        congr 1
        ac_rfl
      _ = ((algebraMap K Ω (r : K)) ^ 2) ^ (f * (f + 1)) := pow_mul _ _ _
      _ = (3 : Ω) ^ (f * (f + 1)) := by
        rw [hr', (Nat.even_mul_succ_self f).neg_pow]
  change ((algebraMap K Ω (r : K)) ^ (f + 1) * (alpha : Ω)) ^ (2 * f) =
    algebraMap K Ω (((xi : K) * (3 : K) ^ f) ^ (f + 1))
  rw [mul_pow, hp, ha]
  simp only [map_pow, map_mul, map_ofNat, mul_pow, ← pow_mul]
  exact mul_comm _ _

/-- The actual local coefficient automorphism fixes the entire r factor. -/
theorem normalizingScalar_ratio (f : ℕ) (r : Kˣ) (alpha : Ωˣ)
    (sigma : Ω ≃ₐ[K] Ω) :
    sigma (normalizingScalar f r alpha : Ω) / (normalizingScalar f r alpha : Ω) =
      sigma (alpha : Ω) / (alpha : Ω) := by
  change sigma ((algebraMap K Ω (r : K)) ^ (f + 1) * (alpha : Ω)) /
    ((algebraMap K Ω (r : K)) ^ (f + 1) * (alpha : Ω)) = _
  simpa only [map_one, one_zpow, mul_one, map_pow, AlgEquiv.coe_ringEquiv] using
    CuspidalCohomologyScalarNormalizationR29.normalized_scalar_ratio
      (algebraMap K Ω) (1 : K) ((r : K) ^ (f + 1)) (alpha : Ω) (0 : ℤ)
      one_ne_zero (pow_ne_zero _ r.ne_zero) sigma.toRingEquiv sigma.commutes

#check normalizingScalar
#check normalizingScalar_pow
#check normalizingScalar_ratio

end Feit.G2CoxeterUniformScalarNormalizationR29
