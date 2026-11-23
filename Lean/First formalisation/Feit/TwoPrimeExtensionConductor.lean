import Feit.TwoPrimeExtensionDegree
import Feit.CyclotomicCarrierFieldBound

/-! The actual prescribed cyclic-extension character's field bound in
`exc:e7-two-prime-carrier`. The relative degree is proved from its coefficient
orbit; the ramification hypotheses are the literal output still required
from the source's basic-set detector. No degree, orbit, primary support,
or desired conductor bound is an input to these endpoints. -/

noncomputable section
namespace Feit.TwoPrimeExtensionConductor
open NumberField

theorem five_le_of_prime_ne {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) : 5 ≤ q := by
  have hle := hq.two_le
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two h2
  omega

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    [IsCyclic (A ⧸ N)] (θ : Irr N) (X : CharacterExtensions N θ)
    (hA : BrauerRealisationInput A)

include hA

theorem base_twentyFour {a b : ℕ}
    (hθ : θ.field ≤ cyclotomicField 24)
    (hcard : Nat.card (A ⧸ N) = 2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → 5 ≤ q →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1) :
    X.val.field ≤ cyclotomicField (24 * 2 ^ a * 3 ^ b) ∧
      X.val.conductor ∣ 24 * 2 ^ a * 3 ^ b := by
  have hC : HasCyclotomicConductor X.val.field := by
    rw [← X.val.realization_field]
    exact X.val.realization.hasCyclotomicConductor
  have hd := TwoPrimeExtensionDegree.relative_degree_dvd N θ X (cyclotomicField 24)
    (cyclotomicField_le_closure (by decide)) hθ hA
    (cyclotomicField_le_of_dvd (by decide : 3 ∣ 24)) hcard
  exact CyclotomicCarrierFieldBound.two_three_field_and_conductor a b X.val.field hC hd
    (fun q hq h2 h3 => he q hq (five_le_of_prime_ne hq h2 h3))

theorem base_twentyFour_prime {p a b : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (hθ : θ.field ≤ cyclotomicField (24 * p))
    (hcard : Nat.card (A ⧸ N) = 2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1) :
    X.val.field ≤ cyclotomicField (24 * p * 2 ^ a * 3 ^ b) ∧
      X.val.conductor ∣ 24 * p * 2 ^ a * 3 ^ b := by
  have hC : HasCyclotomicConductor X.val.field := by
    rw [← X.val.realization_field]
    exact X.val.realization.hasCyclotomicConductor
  have hd := TwoPrimeExtensionDegree.relative_degree_dvd N θ X (cyclotomicField (24 * p))
    (cyclotomicField_le_closure (Nat.mul_pos (by decide) hp.pos)) hθ hA
    (cyclotomicField_le_of_dvd (dvd_mul_of_dvd_left (by decide : 3 ∣ 24) p)) hcard
  exact CyclotomicCarrierFieldBound.carrier_field_and_conductor hp hf a b X.val.field hC hd
    (fun q hq h2 h3 hqp => he q hq (five_le_of_prime_ne hq h2 h3) hqp)

end Feit.TwoPrimeExtensionConductor
