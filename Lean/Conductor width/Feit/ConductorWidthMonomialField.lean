import Feit.ConductorWidthMonomialGauss
import Feit.Conductor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Prime.Lemmas

/-! # Actual cyclotomic membership and irrationality of the quadratic Gauss factors

These are the precise inputs for the product-conductor argument. Membership
is proved from the additive character's p-th-root values. Irrationality is
proved from the square of the actual Gauss sum, using primality and rational
square positivity, with no quadratic-field or conductor input assumed.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

theorem addChar_mem_cyclotomic (ψ : AddChar (ZMod p) ℂ) (a : ZMod p) :
    ψ a ∈ cyclotomicField p := by
  apply mem_cyclotomicField_of_pow_eq_one
  rw [← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

theorem quadraticGauss_mem_cyclotomic (ψ : AddChar (ZMod p) ℂ) :
    quadraticGauss p ψ ∈ cyclotomicField p := by
  dsimp only [quadraticGauss, gaussSum]
  apply sum_mem
  intro a _
  rw [quadraticComplex_apply]
  exact mul_mem ((cyclotomicField p).intCast_mem _) (addChar_mem_cyclotomic p ψ a)

theorem quadraticGauss_not_mem_bot (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ)
    (hψ : ψ.IsPrimitive) : quadraticGauss p ψ ∉ (⊥ : IntermediateField ℚ ℂ) := by
  intro h
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp h
  have hs := quadraticGauss_sq p hp ψ hψ
  rw [← hr] at hs
  have hprime : p.Prime := Fact.out
  rcases quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.mpr one_ne_zero) with hq | hq
  · rw [hq] at hs
    have hrq : r ^ 2 = (p : ℚ) := by
      apply (algebraMap ℚ ℂ).injective
      simpa only [map_pow, map_natCast, Int.cast_one, one_mul] using hs
    apply hprime.not_isSquare
    apply Rat.isSquare_natCast_iff.mp
    exact ⟨r, by simpa only [pow_two] using hrq.symm⟩
  · rw [hq] at hs
    have hrq : r ^ 2 = -(p : ℚ) := by
      apply (algebraMap ℚ ℂ).injective
      simpa only [map_pow, map_neg, map_natCast, Int.cast_neg, Int.cast_one,
        neg_one_mul] using hs
    have hpq : (0 : ℚ) < p := by exact_mod_cast hprime.pos
    nlinarith [sq_nonneg r]

end Feit.ConductorWidth.Monomial
