import Feit.CyclotomicCarrierSupportedBound
import Mathlib.Data.Nat.Factorization.Basic

/-! Prime support of the literal least conductor supplies an actual supported
ambient. Together with the proved relative degree and primary separation,
this yields the source conductor bound. Relating support to ramification is
handled through actual inertia in a separate module. -/

noncomputable section
namespace Feit.CyclotomicConductorSupport

theorem dvd_pow_of_prime_support {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ k) : n ∣ k ^ n := by
  apply (Nat.dvd_pow_self_iff hn hk).mpr
  intro q hq
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hp, hs q hp hd, hk⟩

theorem two_three_ambient {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hs : ∀ q : ℕ, q.Prime → q ∣ conductor F → q = 2 ∨ q = 3) :
    F ≤ cyclotomicField (2 ^ (conductor F + 3) * 3 ^ (conductor F + 1)) := by
  have hd : conductor F ∣ 6 ^ conductor F := dvd_pow_of_prime_support
    (conductor_pos hF).ne' (by decide) (by
      intro q hq hqd
      rcases hs q hq hqd with rfl | rfl <;> decide)
  have hlarge : 6 ^ conductor F ∣ 2 ^ (conductor F + 3) * 3 ^ (conductor F + 1) := by
    rw [show 6 = 2 * 3 from rfl, mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 3 (by omega))
  exact (le_cyclotomicField_conductor hF).trans (cyclotomicField_le_of_dvd (hd.trans hlarge))

theorem carrier_ambient {p : ℕ} (hp : p.Prime)
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hs : ∀ q : ℕ, q.Prime → q ∣ conductor F → q = 2 ∨ q = 3 ∨ q = p) :
    F ≤ cyclotomicField (24 * p * 2 ^ conductor F * 3 ^ conductor F * p ^ conductor F) := by
  have hd : conductor F ∣ (2 * 3 * p) ^ conductor F := dvd_pow_of_prime_support
    (conductor_pos hF).ne' (mul_ne_zero (by decide) hp.ne_zero) (by
      intro q hq hqd
      rcases hs q hq hqd with h | h | h
      · rw [h]; exact dvd_mul_of_dvd_left (by decide : 2 ∣ 6) p
      · rw [h]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ 6) p
      · rw [h]; exact dvd_mul_left p 6)
  have hlarge : (2 * 3 * p) ^ conductor F ∣
      24 * p * 2 ^ conductor F * 3 ^ conductor F * p ^ conductor F := by
    rw [mul_pow, mul_pow]
    exact ⟨24 * p, by ring⟩
  exact (le_cyclotomicField_conductor hF).trans (cyclotomicField_le_of_dvd (hd.trans hlarge))

theorem two_three_containment (a b : ℕ) {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (hbase : cyclotomicField 24 ≤ F)
    (hdegree : (cyclotomicField 24).relfinrank F ∣ 2 ^ a * 3 ^ b)
    (hs : ∀ q : ℕ, q.Prime → q ∣ conductor F → q = 2 ∨ q = 3) :
    F ≤ cyclotomicField (24 * 2 ^ a * 3 ^ b) :=
  CyclotomicTwoThreeSupportedBound.containment a b (conductor F) (conductor F)
    hbase (two_three_ambient hF hs) hdegree

theorem carrier_containment {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b : ℕ) {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hbase : cyclotomicField (24 * p) ≤ F)
    (hdegree : (cyclotomicField (24 * p)).relfinrank F ∣ 2 ^ a * 3 ^ b)
    (hs : ∀ q : ℕ, q.Prime → q ∣ conductor F → q = 2 ∨ q = 3 ∨ q = p) :
    F ≤ cyclotomicField (24 * p * 2 ^ a * 3 ^ b) :=
  CyclotomicCarrierSupportedBound.containment hp hf a b
    (conductor F) (conductor F) (conductor F) hbase (carrier_ambient hp hF hs) hdegree

end Feit.CyclotomicConductorSupport
