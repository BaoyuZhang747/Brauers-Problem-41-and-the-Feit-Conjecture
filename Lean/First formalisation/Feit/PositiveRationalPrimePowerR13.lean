import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

/-! A positive rational whose nonzero natural power is a bounded prime
power is itself a prime power with the same exponent bound. -/
namespace Feit.PositiveRationalPrimePowerR13

theorem exists_bounded_exponent (q : ℚ) (p d a N : ℕ)
    (hq : 0 < q) (hp : p.Prime) (hd : 0 < d) (ha : a ≤ d)
    (hpower : q ^ d = (p : ℚ) ^ (N * a)) :
    ∃ m : ℕ, m ≤ N ∧ q = (p : ℚ) ^ m := by
  letI : Fact p.Prime := ⟨hp⟩
  let v : ℤ := padicValRat p q
  have hv : (d : ℤ) * v = (N : ℤ) * (a : ℤ) := by
    have h := congrArg (padicValRat p) hpower
    simpa only [padicValRat.pow, padicValRat.self hp.one_lt,
      mul_one, Nat.cast_mul] using h
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have haZ : (a : ℤ) ≤ d := by exact_mod_cast ha
  have hv0 : 0 ≤ v := by
    apply (mul_nonneg_iff_of_pos_left hdZ).mp
    rw [hv]
    exact mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg a)
  have hvN : v ≤ N := by
    apply (mul_le_mul_iff_right₀ hdZ).mp
    calc
      (d : ℤ) * v = (N : ℤ) * a := hv
      _ ≤ (N : ℤ) * d := mul_le_mul_of_nonneg_left haZ (Int.natCast_nonneg N)
      _ = (d : ℤ) * N := mul_comm _ _
  let m : ℕ := v.toNat
  have hm : (m : ℤ) = v := Int.toNat_of_nonneg hv0
  have hmN : m ≤ N := by
    have h : (m : ℤ) ≤ N := by rw [hm]; exact hvN
    exact_mod_cast h
  have hmd : m * d = N * a := by
    have h : (m : ℤ) * d = (N : ℤ) * a := by rw [hm, mul_comm]; exact hv
    exact_mod_cast h
  refine ⟨m, hmN, (pow_left_inj₀ hq.le (pow_nonneg (Nat.cast_nonneg p) m) hd.ne').mp ?_⟩
  rw [← pow_mul, hmd]
  exact hpower

end Feit.PositiveRationalPrimePowerR13
