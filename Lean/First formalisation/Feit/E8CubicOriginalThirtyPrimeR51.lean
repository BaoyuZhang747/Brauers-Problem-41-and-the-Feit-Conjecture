import Feit.E8CubicOriginalDepletionR51
import Feit.E8CubicOriginalCyclotomicSubstitutionR51
import Mathlib.GroupTheory.OrderOfElement

/-! Original n=30 consequences of the universal cyclotomic prime-divisor
order relation. No final depletion coprimality is among the inputs. -/
namespace Feit.E8CubicOriginalThirtyPrimeR51

theorem prime_one_mod_thirty_of_order_relation (p o k : ℕ) (hp : p.Prime)
    (ho : o ∣ p - 1) (hrel : 30 = o * p ^ k) : Nat.ModEq 30 p 1 := by
  have obstruction (ell : ℕ) (hell : ell.Prime) (hell30 : ell ∣ 30)
      (hellp : ¬ell ∣ p) (hellpred : ¬ell ∣ p - 1) : False := by
    rw [hrel] at hell30
    rcases hell.dvd_mul.mp hell30 with hleft | hright
    · exact hellpred (hleft.trans ho)
    · exact hellp (hell.dvd_of_dvd_pow hright)
  have hpn : ¬p ∣ 30 := by
    intro hd
    have hd' : p ∣ 2 * (3 * 5) := by simpa using hd
    rcases hp.dvd_mul.mp hd' with h2 | h35
    · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst p
      exact obstruction 3 Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
    · rcases hp.dvd_mul.mp h35 with h3 | h5
      · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
        subst p
        exact obstruction 5 (by decide) (by norm_num) (by norm_num) (by norm_num)
      · have heq := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
        subst p
        exact obstruction 3 Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
  have hk : k = 0 := by
    by_contra hk
    apply hpn
    rw [hrel]
    exact dvd_mul_of_dvd_right (dvd_pow_self p hk) o
  have ho30 : o = 30 := by simpa [hk] using hrel.symm
  exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr (ho30 ▸ ho)).symm

/-- Raising by the SAME depleted exponent preserves every original order30. -/
theorem original_order_preserved {M : Type*} [Monoid M] (x : M) (u : ℕ)
    (hx : orderOf x = 30) (hu : u.Coprime 30) : orderOf (x ^ u) = 30 := by
  have hc : (orderOf x).Coprime u := by simpa only [hx] using hu.symm
  exact hc.orderOf_pow.trans hx

/-- Original Phi30 depletion after the original norm/regularity argument.
The order relation is the exact universal cyclotomic root theorem plus finite
field Lagrange; the exceptional primes and substitution are derived here. -/
theorem original_cyclotomic_depletion
    (horder : ∀ Q, 2 ≤ Q → ∀ p, p.Prime →
      p ∣ E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm 30 Q →
      ∃ o k : ℕ, o ∣ p - 1 ∧ 30 = o * p ^ k)
    (q₀ r m₀ u₀ : ℕ) (hq₀ : 2 ≤ q₀) (hr : 0 < r)
    (hu₀ : 0 < u₀) (hu₀r : u₀ ∣ r) (hu₀mod : Nat.ModEq 3 u₀ 1)
    (hu₀cop : u₀.Coprime 30)
    (hm₀ : m₀ ∣ E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm 30 (q₀ ^ u₀)) :
    ∃ u : ℕ, 0 < u ∧ u ∣ r ∧ Nat.ModEq 3 u 1 ∧ u.Coprime 30 ∧
      m₀ ∣ E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm 30 (q₀ ^ u) ∧
      (r / u).Coprime (E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm 30 (q₀ ^ u)) := by
  apply E8CubicOriginalDepletionR51.original_depletion_after_support
      (E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm 30)
      ?_ ?_ q₀ r m₀ u₀ hq₀ hr hu₀ hu₀r hu₀mod hu₀cop hm₀
  · intro Q hQ p hp hpN
    obtain ⟨o, k, ho, hrel⟩ := horder Q hQ p hp hpN
    exact prime_one_mod_thirty_of_order_relation p o k hp ho hrel
  · intro Q hQ p hp hpN
    obtain ⟨o, k, ho, hrel⟩ := horder Q hQ p hp hpN
    have hm := prime_one_mod_thirty_of_order_relation p o k hp ho hrel
    have hc : p.Coprime 30 := Nat.coprime_of_mul_modEq_one 1 (by simpa using hm)
    exact E8CubicOriginalCyclotomicSubstitutionR51.cyclotomicNorm_dvd_prime_power
      30 Q p hp (hp.coprime_iff_not_dvd.mp hc)

end Feit.E8CubicOriginalThirtyPrimeR51
