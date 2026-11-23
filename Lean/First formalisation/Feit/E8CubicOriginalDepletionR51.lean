import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-!
The original order-thirty depletion. Each step removes one prime from the
remaining field degree and raises the SAME parameter to that prime. Strong
induction proves termination; final coprimality is never an input.
-/
namespace Feit.E8CubicOriginalDepletionR51

set_option maxHeartbeats 200000

/-- A prime congruent to one modulo three cannot divide thirty. -/
theorem prime_one_mod_three_coprime_thirty {p : ℕ} (hp : p.Prime)
    (hmod : Nat.ModEq 3 p 1) : p.Coprime 30 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hd' : p ∣ 2 * (3 * 5) := by simpa using hd
    rcases hp.dvd_mul.mp hd' with h2 | h35
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · rcases hp.dvd_mul.mp h35 with h3 | h5
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5))
  rcases hcases with rfl | rfl | rfl <;> norm_num [Nat.ModEq] at hmod

/-- Depletion for the SAME parameter and varying norm polynomial. The two
inputs are local prime-coordinate and divisibility facts, not a final state. -/
theorem exists_depletion (N : ℕ → ℕ) (d : ℕ)
    (hprime : ∀ Q, 2 ≤ Q → ∀ p, p.Prime → p ∣ N Q →
      Nat.ModEq d p 1 ∧ p.Coprime 30)
    (hstep : ∀ Q, 2 ≤ Q → ∀ p, p.Prime → p ∣ N Q → N Q ∣ N (Q ^ p))
    (r Q : ℕ) (hr : 0 < r) (hQ : 2 ≤ Q) :
    ∃ u : ℕ, 0 < u ∧ u ∣ r ∧ Nat.ModEq d u 1 ∧ u.Coprime 30 ∧
      N Q ∣ N (Q ^ u) ∧ (r / u).Coprime (N (Q ^ u)) := by
  induction r using Nat.strong_induction_on generalizing Q with
  | h r ih =>
    by_cases hc : r.Coprime (N Q)
    · exact ⟨1, by omega, one_dvd r, Nat.ModEq.refl 1, by simp, by simp, by simpa using hc⟩
    obtain ⟨p, hp, hpr, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hrp : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hpr) hp.pos
    have hQp : 2 ≤ Q ^ p := hQ.trans (le_self_pow (by omega) hp.ne_zero)
    obtain ⟨v, hvpos, hvr, hvmod, hvcop, hvN, hvc⟩ :=
      ih (r / p) (Nat.div_lt_self hr hp.one_lt) (Q ^ p) hrp hQp
    obtain ⟨hpmod, hpcop⟩ := hprime Q hQ p hp hpN
    refine ⟨p * v, Nat.mul_pos hp.pos hvpos,
      Nat.mul_dvd_of_dvd_div hpr hvr, ?_, ?_, ?_, ?_⟩
    · simpa using hpmod.mul hvmod
    · exact hpcop.mul_left hvcop
    · simpa only [pow_mul] using (hstep Q hQ p hp hpN).trans hvN
    · simpa only [Nat.div_div_eq_div_mul, pow_mul] using hvc

/-- Remove all primes supported on the ORIGINAL residual modulus before the
regular-torus argument. No maximal-divisor or final-coprimality input. -/
theorem exists_original_supported_part (m₀ r Q : ℕ) (hr : 0 < r) (hQ : 2 ≤ Q)
    (hsupport : ∀ p, p.Prime → p ∣ m₀ → Nat.ModEq 3 p 1) :
    ∃ u₀ : ℕ, 0 < u₀ ∧ u₀ ∣ r ∧ Nat.ModEq 3 u₀ 1 ∧
      u₀.Coprime 30 ∧ (r / u₀).Coprime m₀ := by
  obtain ⟨u, hu, hur, hum, huc, _, hfinal⟩ :=
    exists_depletion (fun _ => m₀) 3
      (fun _ _ p hp hpm => ⟨hsupport p hp hpm,
        prime_one_mod_three_coprime_thirty hp (hsupport p hp hpm)⟩)
      (fun _ _ _ _ _ => dvd_rfl) r Q hr hQ
  exact ⟨u, hu, hur, hum, huc, hfinal⟩

/-- Compose the original supported-part reduction with all later depletion
steps. The geometric norm argument supplies only the intervening m₀ divisibility. -/
theorem original_depletion_after_support (N : ℕ → ℕ)
    (hprime : ∀ Q, 2 ≤ Q → ∀ p, p.Prime → p ∣ N Q → Nat.ModEq 30 p 1)
    (hstep : ∀ Q, 2 ≤ Q → ∀ p, p.Prime → p ∣ N Q → N Q ∣ N (Q ^ p))
    (q₀ r m₀ u₀ : ℕ) (hq₀ : 2 ≤ q₀) (hr : 0 < r)
    (hu₀ : 0 < u₀) (hu₀r : u₀ ∣ r) (hu₀mod : Nat.ModEq 3 u₀ 1)
    (hu₀cop : u₀.Coprime 30) (hm₀ : m₀ ∣ N (q₀ ^ u₀)) :
    ∃ u : ℕ, 0 < u ∧ u ∣ r ∧ Nat.ModEq 3 u 1 ∧ u.Coprime 30 ∧
      m₀ ∣ N (q₀ ^ u) ∧ (r / u).Coprime (N (q₀ ^ u)) := by
  have hr₁ : 0 < r / u₀ := Nat.div_pos (Nat.le_of_dvd hr hu₀r) hu₀
  have hQ₁ : 2 ≤ q₀ ^ u₀ := hq₀.trans (le_self_pow (by omega) (Nat.ne_of_gt hu₀))
  obtain ⟨v, hv, hvr, hvm, hvc, hvN, hfinal⟩ :=
    exists_depletion N 30
      (fun Q hQ p hp hpN => ⟨hprime Q hQ p hp hpN,
        Nat.coprime_of_mul_modEq_one 1 (by simpa using hprime Q hQ p hp hpN)⟩)
      hstep (r / u₀) (q₀ ^ u₀) hr₁ hQ₁
  refine ⟨u₀ * v, Nat.mul_pos hu₀ hv, Nat.mul_dvd_of_dvd_div hu₀r hvr,
    ?_, hu₀cop.mul_left hvc, ?_, ?_⟩
  · have hv3 : Nat.ModEq 3 v 1 := Nat.ModEq.of_dvd (by norm_num) hvm
    simpa using hu₀mod.mul hv3
  · simpa only [pow_mul] using hm₀.trans hvN
  · simpa only [Nat.div_div_eq_div_mul, pow_mul] using hfinal

/-- The final exponent divides the original prime-to-three factor t. -/
theorem original_exponent_dvd_t {u r t a : ℕ} (hur : u ∣ r)
    (hmod : Nat.ModEq 3 u 1) (hr : r = 3 ^ a * t) : u ∣ t := by
  have hc : u.Coprime 3 := Nat.coprime_of_mul_modEq_one 1 (by simpa using hmod)
  exact (hc.pow_right a).dvd_of_dvd_mul_left (hr ▸ hur)

end Feit.E8CubicOriginalDepletionR51
