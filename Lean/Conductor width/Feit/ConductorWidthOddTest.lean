import Feit.ConductorWidthAvoidance

/-! The odd-prime exclusion in the equality case of the logarithmic bound. -/

noncomputable section
namespace Feit.ConductorWidth
open scoped Classical

theorem geometricThreshold_two (n : ℕ) : geometricThreshold 2 n = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [geometricThreshold]
  | succ n ih =>
      rw [geometricThreshold, ih, pow_succ]
      have hp : 0 < 2 ^ (n + 1) := by positivity
      omega

theorem pow_two_le_geometricThreshold {b n : ℕ} (hb : 3 ≤ b) (hn : 1 ≤ n) :
    2 ^ (n + 1) ≤ geometricThreshold b n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hz : n = 0
      · subst n
        simp only [geometricThreshold, mul_one]
        norm_num
        omega
      have hh := ih (by omega)
      have hm := Nat.mul_le_mul (show 2 ≤ b by omega) hh
      rw [geometricThreshold, pow_succ]
      omega

/-- At the binary threshold, one test assigned to an odd prime makes the
prime-wise avoidance bounds strict enough to use one fewer character. -/
theorem short_cover_of_odd_test {T A : Type*} [CommGroup A] [Finite A]
    (s : Finset T) (J : T → Subgroup A) (p : T → ℕ)
    (hprime : ∀ t ∈ s, (p t).Prime) (hdvd : ∀ t ∈ s, p t ∣ Nat.card (J t))
    {k : ℕ} (hk : 2 ≤ k) (hcard : s.card ≤ 2 ^ k - 1)
    (hodd : ∃ t ∈ s, p t ≠ 2) :
    ∃ η : Fin (k - 1) → A →* ℂˣ,
      ∀ t ∈ s, ∃ j : Fin (k - 1), η j ∉ annihilator (J t) := by
  classical
  apply primary_avoidance s J p hprime hdvd
  intro q hq
  have hkp : k - 1 + 1 = k := by omega
  by_cases hq2 : q = 2
  · subst q
    rw [geometricThreshold_two, hkp]
    exact (Finset.card_lt_card (Finset.filter_ssubset.mpr hodd)).trans_le hcard
  · obtain ⟨t, ht, hqt⟩ := Finset.mem_image.mp hq
    have hqp : q.Prime := hqt ▸ hprime t ht
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have hbig := pow_two_le_geometricThreshold hq3 (show 1 ≤ k - 1 by omega)
    rw [hkp] at hbig
    have hsmall := (Finset.card_filter_le s (fun t => p t = q)).trans hcard
    have hpos : 0 < 2 ^ k := by positivity
    omega

/-- A family which cannot be covered by `k-1` characters at this threshold
has no odd prime divisor in any of its subgroup orders. -/
theorem prime_divisor_eq_two_of_no_short_cover {T A : Type*} [CommGroup A] [Finite A]
    (s : Finset T) (J : T → Subgroup A) (hne : ∀ t ∈ s, J t ≠ ⊥)
    {k : ℕ} (hk : 2 ≤ k) (hcard : s.card ≤ 2 ^ k - 1)
    (hno : ¬ ∃ η : Fin (k - 1) → A →* ℂˣ,
      ∀ t ∈ s, ∃ j : Fin (k - 1), η j ∉ annihilator (J t))
    {t₀ : T} (ht₀ : t₀ ∈ s) {q : ℕ} (hq : q.Prime) (hqd : q ∣ Nat.card (J t₀)) :
    q = 2 := by
  classical
  by_contra hq2
  let p (t : T) := if t = t₀ then q else (Nat.card (J t)).minFac
  have hp (t : T) (ht : t ∈ s) : (p t).Prime := by
    by_cases h : t = t₀
    · simpa [p, h] using hq
    · have hn : Nat.card (J t) ≠ 1 := fun hc => hne t ht ((J t).eq_bot_iff_card.mpr hc)
      simpa [p, h] using Nat.minFac_prime hn
  have hd (t : T) (ht : t ∈ s) : p t ∣ Nat.card (J t) := by
    by_cases h : t = t₀
    · subst t
      simpa [p] using hqd
    · simpa [p, h] using Nat.minFac_dvd (Nat.card (J t))
  exact hno (short_cover_of_odd_test s J p hp hd hk hcard
    ⟨t₀, ht₀, by simpa [p] using hq2⟩)

end Feit.ConductorWidth
