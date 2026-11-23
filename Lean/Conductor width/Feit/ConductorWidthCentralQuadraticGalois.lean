import Feit.ConductorWidthCentralQuadratic
import Feit.ConductorWidthWeilOuterScalar
import Feit.ConductorWidthQC

/-! The quadratic character on the actual norm-one group evaluates the
norm-similitude discrepancy by the prime-field quadratic character.
The proof is Euler's criterion and the explicit ratio b/Frobenius(b). -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidth ConductorWidthWeil ConductorWidthUnitaryHeisenberg
open QuadraticFiniteFieldTraceOneR2

theorem ratio_half_power {K : Type*} [Field K] (b s : K) (hs : s ≠ 0)
    (k : ℕ) (he : s = b ^ (2 * k + 1)) :
    (b / s) ^ (k + 1) * (s * b) ^ k = 1 := by
  calc
    (b / s) ^ (k + 1) * (s * b) ^ k = b ^ (k + 1 + k) / s := by
      simp only [div_pow, mul_pow, pow_add, pow_one]
      field_simp
      <;> ring
    _ = b ^ (2 * k + 1) / s := by congr 2 <;> omega
    _ = 1 := by rw [← he, div_self hs]

variable (q : ℕ) [Fact q.Prime]

theorem outerScalar_half_power (hq : Admissible q) (a : (ZMod q)ˣ) :
    ((outerScalar q a).val : QuadraticField q) ^ ((q + 1) / 2) =
      (quadraticChar (ZMod q) (a : ZMod q) : QuadraticField q) := by
  have ho := admissible_odd hq
  have hq2 : q = 2 * (q / 2) + 1 := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hm : (q + 1) / 2 = q / 2 + 1 := by omega
  have hs : frob q (normLift q a : QuadraticField q) ≠ 0 :=
    (map_ne_zero (frob q)).mpr (Units.ne_zero _)
  have hf : frob q (normLift q a : QuadraticField q) =
      (normLift q a : QuadraticField q) ^ (2 * (q / 2) + 1) := by
    change sigma (ZMod q) (QuadraticField q) (quadratic_degree q) _ = _
    rw [sigma_apply]
    simpa only [Nat.card_eq_fintype_card, ZMod.card, ← hq2]
  have hmul := ratio_half_power (normLift q a : QuadraticField q)
    (frob q (normLift q a : QuadraticField q)) hs (q / 2) hf
  rw [normLift_property, ← hm, ← outerScalar_val] at hmul
  have hc : ringChar (ZMod q) ≠ 2 := by
    have hq3 := admissible_ge_three hq
    simpa only [ZMod.ringChar_zmod_n] using (show q ≠ 2 by omega)
  have he := congrArg (castF q)
    (quadraticChar_eq_pow_of_char_ne_two' hc (a : ZMod q))
  simp only [map_intCast, map_pow, ZMod.card] at he
  rw [← he] at hmul
  rcases quadraticChar_dichotomy (Units.ne_zero a) with hp | hn
  · simpa only [hp, Int.cast_one, mul_one] using hmul
  · rw [hn, Int.cast_neg, Int.cast_one] at hmul ⊢
    linear_combination -hmul

theorem centralQuadratic_outerScalar (hq : Admissible q) (a : (ZMod q)ˣ) :
    (centralQuadratic q hq (outerScalar q a) : ℂ) =
      (quadraticChar (ZMod q) (a : ZMod q) : ℂ) := by
  rw [centralQuadratic_apply, outerScalar_half_power q hq a]
  rcases quadraticChar_dichotomy (Units.ne_zero a) with hp | hn
  · simp only [hp, Int.cast_one, if_true]
  · simp only [hn, Int.cast_neg, Int.cast_one,
      neg_one_ne_one_of_two_ne_zero (two_ne_zero q hq), if_false]

end Feit.ConductorWidthUnitary
