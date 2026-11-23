import Feit.CyclotomicRamificationConductor

/-! The actual field/conductor paragraph of `exc:e7-two-prime-carrier`:
only the original field C is assumed unramified outside the stated primes;
unramifiedness of the cyclotomic base is computed, and the compositum support
and conductor bound are derived. The degree hypothesis is the relative
degree [K C : K], exactly as in the source. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicCarrierFieldBound
open NumberField IsCyclotomicExtension
open CyclotomicRamificationConductor

theorem prime_not_dvd_twentyFour {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    ¬ q ∣ 24 := by
  intro hd
  rw [show 24 = 2 ^ 3 * 3 from rfl] at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd)

theorem two_three_compositum_containment (a b : ℕ)
    (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    (hdegree : (cyclotomicField 24).relfinrank (cyclotomicField 24 ⊔ C) ∣ 2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 C) = 1) :
    cyclotomicField 24 ⊔ C ≤ cyclotomicField (24 * 2 ^ a * 3 ^ b) := by
  have hK : HasCyclotomicConductor (cyclotomicField 24) := ⟨24, by decide, le_rfl⟩
  letI : NumberField (cyclotomicField 24) := ⟨⟩
  apply CyclotomicConductorSupport.two_three_containment a b (hK.sup hC) le_sup_left hdegree
  intro q hq hqc
  by_contra hs
  have h2 : q ≠ 2 := fun h => hs (Or.inl h)
  have h3 : q ≠ 3 := fun h => hs (Or.inr h)
  letI : Fact q.Prime := ⟨hq⟩
  exact prime_not_dvd_conductor_sup_of_unramified (cyclotomicField 24) C hK hC q
    (IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd q (cyclotomicField 24)
      (prime_not_dvd_twentyFour hq h2 h3)) (he q hq h2 h3) hqc

theorem carrier_compositum_containment {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b : ℕ) (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    (hdegree : (cyclotomicField (24 * p)).relfinrank (cyclotomicField (24 * p) ⊔ C) ∣
      2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ p →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 C) = 1) :
    cyclotomicField (24 * p) ⊔ C ≤ cyclotomicField (24 * p * 2 ^ a * 3 ^ b) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hK : HasCyclotomicConductor (cyclotomicField (24 * p)) := ⟨24 * p, by positivity, le_rfl⟩
  letI : NumberField (cyclotomicField (24 * p)) := ⟨⟩
  apply CyclotomicConductorSupport.carrier_containment hp hf a b (hK.sup hC) le_sup_left hdegree
  intro q hq hqc
  by_contra hs
  have h2 : q ≠ 2 := fun h => hs (Or.inl h)
  have h3 : q ≠ 3 := fun h => hs (Or.inr (Or.inl h))
  have hqp : q ≠ p := fun h => hs (Or.inr (Or.inr h))
  letI : Fact q.Prime := ⟨hq⟩
  have hqn : ¬ q ∣ 24 * p := fun hd => (hq.dvd_mul.mp hd).elim
    (prime_not_dvd_twentyFour hq h2 h3)
    (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  exact prime_not_dvd_conductor_sup_of_unramified (cyclotomicField (24 * p)) C hK hC q
    (IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd q (cyclotomicField (24 * p)) hqn)
    (he q hq h2 h3 hqp) hqc

theorem two_three_field_and_conductor (a b : ℕ)
    (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    (hdegree : (cyclotomicField 24).relfinrank (cyclotomicField 24 ⊔ C) ∣ 2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 C) = 1) :
    C ≤ cyclotomicField (24 * 2 ^ a * 3 ^ b) ∧ conductor C ∣ 24 * 2 ^ a * 3 ^ b := by
  have h := le_sup_right.trans (two_three_compositum_containment a b C hC hdegree he)
  exact ⟨h, conductor_dvd_cyclotomic_index (by positivity) h⟩

theorem carrier_field_and_conductor {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b : ℕ) (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    (hdegree : (cyclotomicField (24 * p)).relfinrank (cyclotomicField (24 * p) ⊔ C) ∣
      2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ p →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 C) = 1) :
    C ≤ cyclotomicField (24 * p * 2 ^ a * 3 ^ b) ∧
      conductor C ∣ 24 * p * 2 ^ a * 3 ^ b := by
  have h := le_sup_right.trans (carrier_compositum_containment hp hf a b C hC hdegree he)
  exact ⟨h, conductor_dvd_cyclotomic_index (by positivity) h⟩

end Feit.CyclotomicCarrierFieldBound
