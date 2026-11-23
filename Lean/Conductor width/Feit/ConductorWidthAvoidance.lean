import Feit.ConductorWidthPrimary

/-! The actual finite-abelian primary-avoidance lemma used in threshold
rigidity. Prime-order elements are supplied by Cauchy's theorem. -/

noncomputable section
namespace Feit.ConductorWidth
open scoped Classical

/-- For each subgroup choose a prime divisor of its order. If each prime
class has fewer than `1+p+...+p^n` tests, then `n` genuine complex linear
characters collectively detect every subgroup. This is the manuscript's
primary-avoidance lemma; no character-selection outcome is assumed. -/
theorem primary_avoidance {T A : Type*} [CommGroup A] [Finite A]
    (s : Finset T) (J : T → Subgroup A) (p : T → ℕ)
    (hprime : ∀ t ∈ s, (p t).Prime) (hdvd : ∀ t ∈ s, p t ∣ Nat.card (J t))
    {n : ℕ} (hcount : ∀ q ∈ s.image p,
      (s.filter (fun t => p t = q)).card < geometricThreshold q n) :
    ∃ η : Fin n → A →* ℂˣ, ∀ t ∈ s, ∃ j : Fin n, η j ∉ annihilator (J t) := by
  classical
  have element (t : T) : ∃ g : A, t ∈ s → g ∈ J t ∧ orderOf g = p t := by
    by_cases ht : t ∈ s
    · letI : Fact (p t).Prime := ⟨hprime t ht⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := J t) (p t) (hdvd t ht)
      exact ⟨g, fun _ => ⟨g.property, (Subgroup.orderOf_coe g).trans hg⟩⟩
    · exact ⟨1, fun h => (ht h).elim⟩
  choose g hg using element
  obtain ⟨η, hη⟩ := prime_order_avoidance s p g hprime (fun t ht => (hg t ht).2) hcount
  refine ⟨η, ?_⟩
  intro t ht
  obtain ⟨j, hj⟩ := hη t ht
  exact ⟨j, fun h => hj (h (g t) (hg t ht).1)⟩

end Feit.ConductorWidth
