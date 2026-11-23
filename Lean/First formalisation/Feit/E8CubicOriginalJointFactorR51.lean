import Feit.E8CubicOriginalTorusPolynomialsR51
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The original rank-eight common-factor selection and the final element
selection inside the same finite torus. The actual Weyl polynomial and
rational torus are supplied by the published dictionary; their common
support and the required element order are deductions. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalJointFactorR51

theorem original_surviving_factor_unique (s : Finset ℕ)
    (hs : ∀ d ∈ s, d = 9 ∨ d = 10 ∨ d = 14)
    (hrank : ∑ d ∈ s, d.totient ≤ 8)
    {d e : ℕ} (hd : d ∈ s) (he : e ∈ s) : d = e := by
  by_contra hne
  have hsub : ({d, e} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hd
    · exact he
  have hle := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i.totient) hsub
  have hpair : d.totient + e.totient ≤ 8 := by
    simpa only [Finset.sum_pair hne] using hle.trans hrank
  exact (E8CubicOriginalTorusPolynomialsR51.original_distinct_large_factors
    d e (hs d hd) (hs e he) hne).not_ge hpair

/-- Primewise membership in surviving factors of the SAME rank-eight
polynomial forces the entire squarefree support into one factor. -/
theorem original_common_factor (m : ℕ) (hm : Squarefree m)
    (s : Finset ℕ) (hs : ∀ d ∈ s, d = 9 ∨ d = 10 ∨ d = 14)
    (hrank : ∑ d ∈ s, d.totient ≤ 8) (value : ℕ → ℕ)
    (hsource : ∀ ell ∈ m.primeFactors, ∃ d ∈ s, ell ∣ value d) :
    m = 1 ∨ ∃ d ∈ s, m ∣ value d := by
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  right
  have hm0 : m ≠ 0 := hm.ne_zero
  have hgt : 1 < m := by omega
  obtain ⟨ell, hell⟩ := Nat.nonempty_primeFactors.mpr hgt
  obtain ⟨d, hd, _⟩ := hsource ell hell
  refine ⟨d, hd, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hm]
  apply Finset.prod_primes_dvd (value d)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    obtain ⟨e, he, hpe⟩ := hsource p hp
    have hed : e = d := original_surviving_factor_unique s hs hrank he hd
    simpa only [hed] using hpe

/-- Apply the existing Cauchy and finite-abelian exponent theorems to the
same torus. No reconstruction of finite abelian group theory is needed. -/
theorem original_squarefree_torus_element {T : Type*} [CommGroup T] [Finite T]
    (m : ℕ) (hm : Squarefree m) (hdiv : m ∣ Nat.card T) :
    ∃ x : T, orderOf x = m := by
  have hme : m ∣ Monoid.exponent T := by
    rw [← Nat.prod_primeFactors_of_squarefree hm]
    apply Finset.prod_primes_dvd (Monoid.exponent T)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := T) p
        ((Nat.dvd_of_mem_primeFactors hp).trans hdiv)
      simpa only [hx] using Monoid.order_dvd_exponent x
  obtain ⟨x, hx⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite (G := T))
  have hd : m ∣ orderOf x := by simpa only [hx] using hme
  exact ⟨x ^ (orderOf x / m),
    orderOf_pow_orderOf_div (orderOf_pos x).ne' hd⟩

end Feit.E8CubicOriginalJointFactorR51
