import Feit.CyclicLineCoordinates

/-! The order-two comparison needed in the finite cyclic-pair construction.
Both statements concern actual complex units or actual linear characters;
equality is derived from the shared triviality test. -/

noncomputable section
namespace Feit.TwoElementLinearCharacters

/-- Square roots of unity are determined by whether they are one. -/
theorem units_eq_of_trivial_iff (x y : ℂˣ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : x = 1 ↔ y = 1) : x = y := by
  rcases Units.eq_or_eq_neg_of_sq_eq_sq x 1 (by simpa using hx) with hx' | hx'
  · exact hx'.trans (h.mp hx').symm
  · rcases Units.eq_or_eq_neg_of_sq_eq_sq y 1 (by simpa using hy) with hy' | hy'
    · exact (h.mpr hy').trans hy'.symm
    · exact hx'.trans hy'.symm

/-- The two-element group has exactly two actual complex linear characters. -/
theorem card_characters {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 2) :
    Nat.card (G →* ℂˣ) = 2 := by
  let : IsCyclic G := isCyclic_of_prime_card hG
  let : CommGroup G := IsCyclic.commGroup
  calc
    Nat.card (G →* ℂˣ) = Nat.card (Multiplicative (ZMod (Nat.card G))) :=
      Nat.card_congr CyclicLineCoordinates.coordinates.toEquiv
    _ = 2 := by simp [hG]

/-- Two actual lines on a group of order two coincide if and only if their
triviality tests coincide. -/
theorem eq_of_trivial_iff {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 2)
    (ℓ μ : G →* ℂˣ) (h : ℓ = 1 ↔ μ = 1) : ℓ = μ := by
  classical
  by_cases hℓ : ℓ = 1
  · exact hℓ.trans (h.mp hℓ).symm
  · have hμ : μ ≠ 1 := fun hm => hℓ (h.mpr hm)
    obtain ⟨ν, _, hν⟩ := (Nat.card_eq_two_iff' (1 : G →* ℂˣ)).mp (card_characters hG)
    exact (hν ℓ hℓ).trans (hν μ hμ).symm

end Feit.TwoElementLinearCharacters
