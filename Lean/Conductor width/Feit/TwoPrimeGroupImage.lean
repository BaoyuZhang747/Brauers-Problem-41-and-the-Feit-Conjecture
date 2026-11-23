import Mathlib.GroupTheory.Sylow

/-! A nontrivial actual subgroup of a finite group of order 2^a 3^b
contains an element of order two or three. This is the finite-image step
in `two_prime_extensions.tex`; it assumes no character action or orbit data. -/

namespace Feit.TwoPrimeGroupImage

variable {G : Type*} [Group G] [Finite G]

theorem exists_prime_order (U : Subgroup G) {a b : ℕ}
    (hcard : Nat.card G = 2 ^ a * 3 ^ b) (hU : U ≠ ⊥) :
    ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ ∃ x : U, orderOf (x : G) = r := by
  have hcardU : Nat.card U ≠ 1 := fun h => hU (U.eq_bot_of_card_eq h)
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hcardU
  have hrdvdG : r ∣ 2 ^ a * 3 ^ b :=
    hcard ▸ hrdvd.trans U.card_subgroup_dvd_card
  have hr23 : r = 2 ∨ r = 3 := by
    rcases hr.dvd_mul.mp hrdvdG with h2 | h3
    · exact Or.inl (Nat.prime_eq_prime_of_dvd_pow hr Nat.prime_two h2)
    · exact Or.inr (Nat.prime_eq_prime_of_dvd_pow hr Nat.prime_three h3)
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r hrdvd
  exact ⟨r, hr23, x, (Subgroup.orderOf_coe x).trans hx⟩

theorem exists_prime_order_map {Γ : Type*} [Group Γ] (f : Γ →* G)
    {a b : ℕ} (hcard : Nat.card G = 2 ^ a * 3 ^ b) (hf : f ≠ 1) :
    ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ ∃ σ : Γ, orderOf (f σ) = r := by
  have hrange : f.range ≠ ⊥ := by
    intro he
    apply hf
    apply MonoidHom.ext
    intro σ
    have hm : f σ ∈ (⊥ : Subgroup G) := he ▸ (show f σ ∈ f.range from ⟨σ, rfl⟩)
    exact hm
  obtain ⟨r, hr, x, hx⟩ := exists_prime_order f.range hcard hrange
  obtain ⟨σ, hσ⟩ := x.property
  exact ⟨r, hr, σ, hσ ▸ hx⟩

end Feit.TwoPrimeGroupImage
