import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar arithmetic for the rational-algebra extension criterion.  The
intertwiner algebra and its positive adjoint norm are separate inputs. -/
namespace Feit.RationalNormScalarR53

theorem positive_power_one {x : ℚ} {f : ℕ} (hx : 0 < x) (hf : 0 < f)
    (h : x ^ f = 1) : x = 1 :=
  (pow_eq_one_iff_of_nonneg hx.le hf.ne').mp h

theorem scalar_period_iff {t c ε : ℚ} {f : ℕ}
    (ht : t ≠ 0) (hc : 0 < c) (hf : 0 < f) (hε : ε = 1 ∨ ε = -1) :
    t ^ (2 * f) * ε * c ^ f = 1 ↔ ε = 1 ∧ t ^ 2 * c = 1 := by
  have hpos : 0 < t ^ 2 * c := mul_pos (sq_pos_of_ne_zero ht) hc
  have hrewrite : t ^ (2 * f) * ε * c ^ f = ε * (t ^ 2 * c) ^ f := by
    rw [pow_mul, mul_pow]
    ring
  rw [hrewrite]
  constructor
  · intro h
    rcases hε with rfl | rfl
    · refine ⟨rfl, positive_power_one hpos hf ?_⟩
      simpa using h
    · have hp := pow_pos hpos f
      nlinarith
  · rintro ⟨rfl, heq⟩
    simp [heq]

theorem rational_square_iff_normalizer {c : ℚ} (hc : 0 < c) :
    (∃ t : ℚ, t ≠ 0 ∧ t ^ 2 * c = 1) ↔ ∃ r : ℚ, r ^ 2 = c := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t⁻¹, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    calc
      t ^ 2 * (t⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
      _ = t ^ 2 * c := h.symm
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by intro h; simp [h] at hr; linarith
    refine ⟨r⁻¹, inv_ne_zero hr0, ?_⟩
    rw [inv_pow, hr, inv_mul_cancel₀ hc.ne']

theorem exists_scalar_period_iff {c ε : ℚ} {f : ℕ}
    (hc : 0 < c) (hf : 0 < f) (hε : ε = 1 ∨ ε = -1) :
    (∃ t : ℚ, t ≠ 0 ∧ t ^ (2 * f) * ε * c ^ f = 1) ↔
      ε = 1 ∧ ∃ r : ℚ, r ^ 2 = c := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨he, hn⟩ := (scalar_period_iff ht hc hf hε).mp h
    exact ⟨he, (rational_square_iff_normalizer hc).mp ⟨t, ht, hn⟩⟩
  · rintro ⟨he, hr⟩
    obtain ⟨t, ht, hn⟩ := (rational_square_iff_normalizer hc).mpr hr
    exact ⟨t, ht, (scalar_period_iff ht hc hf hε).mpr ⟨he, hn⟩⟩

end Feit.RationalNormScalarR53
