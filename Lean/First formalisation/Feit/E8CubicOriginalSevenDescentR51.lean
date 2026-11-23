import Feit.E8CubicOriginalTorusDescentR51
import Mathlib.Data.Nat.Squarefree

/-! The original joint-torus coprimality split. These are the exact
arithmetic joins from the supported exponent to cyclotomic descent;
the exceptional seven case remains explicit. -/
set_option Elab.async false
namespace Feit.E8CubicOriginalSevenDescentR51

theorem original_order_coprime_except_seven (u d : ℕ) (hu : u.Coprime 30)
    (hd : d = 2 ∨ d = 6 ∨ d = 9 ∨ d = 10 ∨ d = 14 ∨ d = 18)
    (hseven : d = 14 → ¬7 ∣ u) : u.Coprime d := by
  have h900 : u.Coprime (30 ^ 2) := hu.pow_right 2
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h900.of_dvd_right (by norm_num)
  · exact h900.of_dvd_right (by norm_num)
  · exact h900.of_dvd_right (by norm_num)
  · exact h900.of_dvd_right (by norm_num)
  · have h2 : u.Coprime 2 := hu.of_dvd_right (by norm_num)
    have h7 : u.Coprime 7 :=
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (hseven rfl)).symm
    exact h2.mul_right h7
  · exact h900.of_dvd_right (by norm_num)

theorem original_supported_quotient_excludes_seven (m u : ℕ)
    (hm : Squarefree m) (hseven : 7 ∣ m)
    (hsupport : ∀ p, p.Prime → p ∣ u → p ∣ m / 7) : ¬7 ∣ u := by
  intro hu
  have hdiv : 7 ∣ m / 7 := hsupport 7 (by decide) hu
  have hsq : 7 * 7 ∣ m := by
    have hh := Nat.mul_dvd_mul_left 7 hdiv
    rwa [Nat.mul_div_cancel' hseven] at hh
  exact (Nat.squarefree_iff_prime_squarefree.mp hm 7 (by decide)) hsq

theorem original_seven_order_cases (d : ℕ) (hdiv : d ∣ 6)
    (hd : d = 2 ∨ d = 6 ∨ d = 9 ∨ d = 10 ∨ d = 14 ∨ d = 18) :
    d = 2 ∨ d = 6 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at *

theorem original_fourteen_support_prime_bound (ell : ℕ) (hell : ell.Prime)
    (horder : 14 ∣ ell - 1) (hthree : ell % 3 = 1) : 43 ≤ ell ∧ ell ≠ 7 := by
  obtain ⟨k, hk⟩ := horder
  have hp := hell.two_le
  omega

end Feit.E8CubicOriginalSevenDescentR51
