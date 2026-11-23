import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Concrete element-order witnesses

The elementary power step in the updated manuscript, `elem:linear` and
`elem:descent`. All witnesses are elements of the stated group; subgroup
inclusion preserves their actual `orderOf`.
-/

namespace Feit

universe u v

/-- The group contains an element whose order is exactly `n`. -/
def HasElementOrder (G : Type u) [Group G] (n : ℕ) : Prop :=
  ∃ g : G, orderOf g = n

theorem hasElementOrder_one (G : Type u) [Group G] : HasElementOrder G 1 :=
  ⟨1, orderOf_one⟩

/-- The explicit power used in the manuscript has the requested divisor order. -/
theorem orderOf_power_divisor {G : Type u} [Group G] [Finite G]
    (g : G) {n : ℕ} (hn : n ∣ orderOf g) :
    orderOf (g ^ (orderOf g / n)) = n :=
  orderOf_pow_orderOf_div (orderOf_pos g).ne' hn

/-- Every divisor of an element order in a finite group is an element order. -/
theorem HasElementOrder.of_dvd {G : Type u} [Group G] [Finite G]
    {m n : ℕ} (hm : HasElementOrder G m) (hn : n ∣ m) :
    HasElementOrder G n := by
  obtain ⟨g, hg⟩ := hm
  refine ⟨g ^ (orderOf g / n), orderOf_power_divisor g ?_⟩
  simpa only [hg] using hn

/-- An injective group homomorphism preserves an exact element-order witness. -/
theorem HasElementOrder.map_of_injective {G : Type u} {H : Type v}
    [Group G] [Group H] (f : G →* H) (hf : Function.Injective f)
    {n : ℕ} (hn : HasElementOrder G n) : HasElementOrder H n := by
  obtain ⟨g, hg⟩ := hn
  exact ⟨f g, (orderOf_injective f hf g).trans hg⟩

/-- A witness in a subgroup is a witness in the original ambient group. -/
theorem HasElementOrder.of_subgroup {G : Type u} [Group G]
    (H : Subgroup G) {n : ℕ} (hn : HasElementOrder H n) :
    HasElementOrder G n :=
  hn.map_of_injective H.subtype H.subtype_injective

/-- The full last step of subgroup descent: take a power inside the subgroup,
then include that element in the original group. -/
theorem HasElementOrder.of_subgroup_dvd {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) {m n : ℕ} (hm : HasElementOrder H m) (hn : n ∣ m) :
    HasElementOrder G n :=
  (hm.of_dvd hn).of_subgroup H

/-- Proper subgroups strictly decrease the induction measure. -/
theorem subgroup_card_lt_of_ne_top {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H < Nat.card G := by
  exact Nat.lt_of_not_ge fun h => hH (H.eq_top_of_le_card h)

end Feit
