import Mathlib.GroupTheory.PGroup

/-! A prime-group orbit in a prime-power sized set has cardinality dividing
that set size. Merely bounding the orbit cardinality would not suffice. -/

namespace Feit.PGroupOrbitDivisibility

open MulAction

variable {G α : Type*} [Group G] [MulAction G α] [Finite α]

theorem card_orbit_dvd {p a : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hα : Nat.card α = p ^ a) (x : α) : Nat.card (orbit G x) ∣ p ^ a := by
  obtain ⟨b, hb⟩ := hG.card_orbit x
  have hle : Nat.card (orbit G x) ≤ Nat.card α :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [hb, hα] at hle
  rw [hb]
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle)

end Feit.PGroupOrbitDivisibility
