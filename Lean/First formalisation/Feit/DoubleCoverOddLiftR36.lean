import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.Parity

/-! The odd-order lift used in the original 2.G2(4) cover argument.
Only the literal quotient map and its kernel of order two are used. -/
namespace Feit.DoubleCoverOddLiftR36

/-- An odd-order quotient element has a lift of the same order.
For any lift t, the explicit choice is t^(orderOf u + 1). -/
theorem exists_odd_order_lift {E G : Type*} [Group E] [Group G]
    (p : E →* G) (hp : Function.Surjective p) (hker : Nat.card p.ker = 2)
    (u : G) (hodd : Odd (orderOf u)) :
    ∃ x : E, p x = u ∧ orderOf x = orderOf u := by
  obtain ⟨t, ht⟩ := hp u
  let d := orderOf u
  have hd : u ^ d = 1 := pow_orderOf_eq_one u
  have htker : t ^ d ∈ p.ker := by
    change p (t ^ d) = 1
    rw [map_pow, ht, hd]
  let a : p.ker := ⟨t ^ d, htker⟩
  have ha : a ^ 2 = 1 := by
    rw [← hker]
    exact pow_card_eq_one'
  have ht2 : (t ^ d) ^ 2 = 1 :=
    congrArg (fun v : p.ker => (v : E)) ha
  have heven : 2 ∣ d + 1 := hodd.add_one.two_dvd
  obtain ⟨m, hm⟩ := heven
  have himage : p (t ^ (d + 1)) = u := by
    rw [map_pow, ht, pow_succ, hd, one_mul]
  refine ⟨t ^ (d + 1), himage, ?_⟩
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [pow_right_comm, hm, pow_mul, ht2, one_pow]
  · simpa only [himage] using orderOf_map_dvd p (t ^ (d + 1))

end Feit.DoubleCoverOddLiftR36
