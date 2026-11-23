import Feit.CarterThetaCoefficientReturnR14
import Mathlib.Data.Rat.Cast.Lemmas

/-! Rational square-field normalization of the same literal Carter theta.
Additive composition comes from actual subgroup product geometry. Reverse
cancellation consumes only the raw scalar identity on the original carriers;
it does not assert a root-group or normalized gallery formula. -/
noncomputable section
namespace Feit.CarterThetaNormalizationR14
open RadicalAverageTranslationR14 CarterThetaCoefficientReturnR14

variable {K : Type*} [Field K] [CharZero K]

theorem square_scalar_cancel (s : ℚ) (hs : s ≠ 0) (b : ℕ) :
    ((s ^ b : ℚ) : K) * ((s ^ b : ℚ) : K) * (((s ^ 2) ^ b : ℚ) : K)⁻¹ = 1 := by
  have h : (s : K) ^ b ≠ 0 := pow_ne_zero _ (Rat.cast_ne_zero.mpr hs)
  calc
    _ = ((s : K) ^ b * (s : K) ^ b) * ((s : K) ^ b * (s : K) ^ b)⁻¹ := by
      simp only [Rat.cast_pow, pow_two, mul_pow, Rat.cast_mul]
    _ = 1 := mul_inv_cancel₀ (mul_ne_zero h h)

theorem reverse_cancel {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] (s : ℚ) (hs : s ≠ 0) (q : ℚ) (hq : q = s ^ 2)
    (b : ℕ) (A : X →ₗ[K] Y) (B : Y →ₗ[K] X)
    (hraw : B.comp A = ((q ^ b : ℚ) : K)⁻¹ • (LinearMap.id : X →ₗ[K] X)) :
    (((s ^ b : ℚ) : K) • B).comp (((s ^ b : ℚ) : K) • A) = LinearMap.id := by
  subst q
  calc
    _ = (((s ^ b : ℚ) : K) * ((s ^ b : ℚ) : K)) • (B.comp A) := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    _ = ((((s ^ b : ℚ) : K) * ((s ^ b : ℚ) : K)) *
        (((s ^ 2) ^ b : ℚ) : K)⁻¹) • (LinearMap.id : X →ₗ[K] X) := by
      rw [hraw, smul_smul]
    _ = LinearMap.id := by rw [square_scalar_cancel s hs b, one_smul]

theorem rationalTheta_pow_comp {G M : Type*} [Group G] [Fintype G]
    [AddCommGroup M] [Module K M] (U V W : Subgroup G) (n m : G)
    (s : ℚ) (b c : ℕ)
    (hUW : U ≤ W) (hVW : V.map (MulAut.conj n).toMonoidHom ≤ W)
    (hVU : V.map (MulAut.conj n).toMonoidHom ⊓ U = ⊥)
    (hfactor : ∀ w : W, ∃ v : V.map (MulAut.conj n).toMonoidHom,
      ∃ u : U, (w : G) = (v : G) * (u : G)) :
    (rationalTheta (K := K) (V := M) U n (s ^ b)).comp
      (rationalTheta (K := K) V m (s ^ c)) =
      rationalTheta (K := K) W (n * m) (s ^ (b + c)) := by
  unfold rationalTheta
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    theta_comp U V W n m hUW hVW hVU hfactor]
  simp only [pow_add, Rat.cast_mul]

end Feit.CarterThetaNormalizationR14
