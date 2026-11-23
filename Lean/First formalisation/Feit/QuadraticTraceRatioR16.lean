import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-! The scalar in a trace-zero Hecke quadratic is determined by the second
and third traces. The denominator is proved nonzero from the same quadratic;
no spectral decomposition or choice of a second normalization is used. -/
noncomputable section
namespace Feit.QuadraticTraceRatioR16

theorem scalar_eq_ratio {F B : Type*} [Field F] [Ring B] [Algebra F B]
    (tr : B →ₗ[F] F) (htr : tr 1 ≠ 0) (A : B) (hzero : tr A = 0)
    (c q : F) (hc : c ≠ 0) (hq : q ≠ 0) (hqone : q ≠ 1)
    (hquad : (c • A) ^ 2 = (q - 1) • (c • A) + q • (1 : B)) :
    tr (A ^ 2) ≠ 0 ∧ tr (A ^ 3) ≠ 0 ∧
      c = (q - 1) * tr (A ^ 2) / tr (A ^ 3) := by
  have htwo : c ^ 2 * tr (A ^ 2) = q * tr 1 := by
    simpa only [smul_pow, map_smul, map_add, hzero, smul_eq_mul,
      mul_zero, zero_add] using congrArg tr hquad
  have hcube : (c • A) ^ 3 = (q - 1) • (c • A) ^ 2 + q • (c • A) := by
    calc
      _ = (c • A) ^ 2 * (c • A) := pow_succ (c • A) 2
      _ = ((q - 1) • (c • A) + q • (1 : B)) * (c • A) :=
        congrArg (fun X : B => X * (c • A)) hquad
      _ = _ := by simp only [add_mul, smul_mul_assoc, one_mul, pow_two]
  have hthree : c ^ 3 * tr (A ^ 3) = (q - 1) * (c ^ 2 * tr (A ^ 2)) := by
    simpa only [smul_pow, map_smul, map_add, hzero, smul_eq_mul,
      mul_zero, add_zero] using congrArg tr hcube
  have htwo_ne : tr (A ^ 2) ≠ 0 := by
    intro hz
    apply mul_ne_zero hq htr
    rw [← htwo, hz, mul_zero]
  have hthree_ne : tr (A ^ 3) ≠ 0 := by
    intro hz
    apply mul_ne_zero (sub_ne_zero.mpr hqone) (mul_ne_zero (pow_ne_zero 2 hc) htwo_ne)
    rw [← hthree, hz, mul_zero]
  refine ⟨htwo_ne, hthree_ne, (eq_div_iff hthree_ne).mpr ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  calc
    c ^ 2 * (c * tr (A ^ 3)) = c ^ 3 * tr (A ^ 3) := by ring
    _ = (q - 1) * (c ^ 2 * tr (A ^ 2)) := hthree
    _ = c ^ 2 * ((q - 1) * tr (A ^ 2)) := by ring

theorem endomorphism_scalar_eq_ratio {F V : Type*} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    (A : Module.End F V) (hzero : LinearMap.trace F V A = 0)
    (c q : F) (hc : c ≠ 0) (hq : q ≠ 0) (hqone : q ≠ 1)
    (hquad : (c • A) ^ 2 = (q - 1) • (c • A) + q • (1 : Module.End F V)) :
    LinearMap.trace F V (A ^ 2) ≠ 0 ∧ LinearMap.trace F V (A ^ 3) ≠ 0 ∧
      c = (q - 1) * LinearMap.trace F V (A ^ 2) / LinearMap.trace F V (A ^ 3) := by
  apply scalar_eq_ratio (LinearMap.trace F V) _ A hzero c q hc hq hqone hquad
  rw [LinearMap.trace_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F) (M := V)).ne'

end Feit.QuadraticTraceRatioR16
