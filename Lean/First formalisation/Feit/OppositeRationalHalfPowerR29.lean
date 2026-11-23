import Feit.CarterSquareCyclicExtensionR16
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact arithmetic extracted from the already reviewed original opposite
wrapper. Integer exponents may be negative; no new mathematical input. -/
noncomputable section
namespace Feit.OppositeRationalHalfPowerR29

theorem rational_half_power (q : ℕ) (hq : 0 < q) (e : ℤ) (s : ℚ)
    (hs : (s : ℝ) = (q : ℝ) ^ ((e : ℝ) / 2)) :
    0 < s ∧ (s : ℂ) ^ 2 = (q : ℂ) ^ e := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsR : 0 < (s : ℝ) := hs.symm ▸ Real.rpow_pos_of_pos hqR _
  refine ⟨by exact_mod_cast hsR, ?_⟩
  have hpR : (s : ℝ) ^ 2 = (q : ℝ) ^ e := by
    rw [hs, ← Real.rpow_mul_natCast hqR.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (e : ℝ) / 2 * 2 = (e : ℝ) by ring, Real.rpow_intCast]
  have hpQ : s ^ 2 = (q : ℚ) ^ e := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_pow, Rat.cast_zpow, Rat.cast_natCast] using hpR
  simpa only [Rat.cast_pow, Rat.cast_zpow, Rat.cast_natCast] using
    congrArg (fun x : ℚ => (x : ℂ)) hpQ

theorem square_half_power_rational (q : ℕ) (hq : 0 < q) (e : ℤ)
    (hsquare : IsSquare q) :
    ∃ s : ℚ, (s : ℝ) = (q : ℝ) ^ ((e : ℝ) / 2) := by
  obtain ⟨t, htq⟩ := hsquare
  have ht : 0 < t := by nlinarith
  refine ⟨(t : ℚ) ^ e, ?_⟩
  rw [Rat.cast_zpow]
  simp only [Rat.cast_natCast]
  rw [htq, Nat.cast_mul, ← pow_two,
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (t : ℝ))]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((e : ℝ) / 2) = (e : ℝ) by ring, Real.rpow_intCast]

end Feit.OppositeRationalHalfPowerR29
