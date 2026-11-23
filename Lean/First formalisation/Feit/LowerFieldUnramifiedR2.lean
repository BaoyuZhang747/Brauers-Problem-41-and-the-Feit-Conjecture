import Feit.CyclotomicInertiaUnramified
import Feit.CyclotomicCarrierFieldBound
import Feit.AbelianTwoConductorBound

/-! Concrete lower-field arithmetic for the resumed detector assembly.

The general prime-to-cyclotomic statement is already proved in
`CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic`.
This module specializes it to the literal bases in `exc:e7-two-prime-carrier`
and to fields contained in a dyadic-times-r cyclotomic field. It also turns
the actual quadratic-degree and ramification-support hypotheses on K0 in
`cla:quadratic-extension-field` into a field/conductor bound on K0 itself.
There is no premise about an upper extension's unramifiedness or field bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.LowerFieldUnramifiedR2
open NumberField IsCyclotomicExtension Ideal

/-- Every prime of the actual lower number field above a prime not dividing
the cyclotomic index is unramified. -/
theorem isUnramifiedAt_of_le_prime_to_cyclotomic
    (m : ℕ) [NeZero m] (p : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField m)
    (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] : Algebra.IsUnramifiedAt ℤ Q := by
  let : NumberField (cyclotomicField m) := ⟨⟩
  let : Algebra K (cyclotomicField m) :=
    (IntermediateField.inclusion hK).toRingHom.toAlgebra
  let : IsScalarTower ℚ K (cyclotomicField m) :=
    IsScalarTower.of_algHom (IntermediateField.inclusion hK)
  let : NumberField K := NumberField.of_tower ℚ (cyclotomicField m) K
  let : IsAbelianGalois ℚ (cyclotomicField m) :=
    IsCyclotomicExtension.isAbelianGalois {m} ℚ (cyclotomicField m)
  let : IsAbelianGalois ℚ K := IsAbelianGalois.tower_bot ℚ K (cyclotomicField m)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx
    (Ideal.span {(p : ℤ)}) Q Gal(K/ℚ)]
  exact CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic m p hm K hK

theorem of_le_twentyFour
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField 24)
    (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  exact CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic
    24 q (CyclotomicCarrierFieldBound.prime_not_dvd_twentyFour hq h2 h3) K hK

/-- The p=3 carrier's lower field is unramified at every source detector prime. -/
theorem of_le_twentyFour_of_five_le
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField 24)
    (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) :
    (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 K) = 1 :=
  of_le_twentyFour K hK q hq (by omega) (by omega)

theorem of_le_twentyFour_mul_prime
    (K : IntermediateField ℚ ℂ) {p : ℕ} (hp : p.Prime)
    (hK : K ≤ cyclotomicField (24 * p))
    (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (hqp : q ≠ p) :
    (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact q.Prime := ⟨hq⟩
  have hqn : ¬ q ∣ 24 * p := fun hd => (hq.dvd_mul.mp hd).elim
    (CyclotomicCarrierFieldBound.prime_not_dvd_twentyFour hq h2 h3)
    (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  exact CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic
    (24 * p) q hqn K hK

/-- The p>=5 carrier's exact outside-prime lower-field hypothesis. -/
theorem of_le_twentyFour_mul_prime_of_five_le
    (K : IntermediateField ℚ ℂ) {p : ℕ} (hp : p.Prime)
    (hK : K ≤ cyclotomicField (24 * p))
    (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q ≠ p) :
    (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 K) = 1 :=
  of_le_twentyFour_mul_prime K hp hK q hq (by omega) (by omega) hqp

/-- A cyclotomic lower-field bound with arbitrary dyadic exponent supplies
actual ramification index one at every odd prime outside r. -/
theorem of_le_two_power_mul
    (K : IntermediateField ℚ ℂ) (a r : ℕ) (hr : 0 < r)
    (hK : K ≤ cyclotomicField (2 ^ a * r))
    (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hqr : ¬ q ∣ r) :
    (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
  let : NeZero (2 ^ a * r) := ⟨by positivity⟩
  let : Fact q.Prime := ⟨hq⟩
  have hqn : ¬ q ∣ 2 ^ a * r := by
    intro hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow hd))
    · exact hqr hd
  exact CyclotomicInertia.ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic
    (2 ^ a * r) q hqn K hK

/-- The quadratic lower field itself has conductor dividing 8*r. The input
`he` is the source's stated ramification support of K0, never the detector's
desired ramification conclusion for the upper character. -/
theorem quadratic_field_and_conductor
    (K : IntermediateField ℚ ℂ) (hK : HasCyclotomicConductor K)
    (hquadratic : Module.finrank ℚ K ≤ 2) {r : ℕ} (hr : 0 < r)
    (he : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ r →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 K) = 1) :
    K ≤ cyclotomicField (8 * r) ∧ conductor K ∣ 8 * r := by
  obtain ⟨n, hn, hKn⟩ := hK
  let : NeZero n := ⟨hn.ne'⟩
  let : FiniteDimensional ℚ K := RelativePrimarySeparation.finite_of_le hKn
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdegree : Module.finrank ℚ K ∣ 2 ^ 1 := by
    have hh : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 := by omega
    rcases hh with hh | hh <;> simp [hh]
  have hK' : HasCyclotomicConductor K := ⟨n, hn, hKn⟩
  simpa only [pow_one, show 4 * 2 = 8 from rfl] using
    (show K ≤ cyclotomicField (4 * 2 ^ 1 * r) ∧ conductor K ∣ 4 * 2 ^ 1 * r from
      ⟨AbelianTwoConductorBound.field_le K hK' hr hdegree he,
        AbelianTwoConductorBound.conductor_dvd K hK' hr hdegree he⟩)

end Feit.LowerFieldUnramifiedR2
