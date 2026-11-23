import Feit.PGroupOrbitDivisibility

/-!
# An odd weighted finite set under a two-group

The parity step in `parts/twice_odd_degree.tex`: an invariant natural
multiplicity with odd total has an odd-multiplicity fixed point. This is
existence, not uniqueness. The eventual application still has to construct
the actual degree-two constituents and their joint group/Galois action.
-/

noncomputable section
namespace Feit.OddWeightedFixedPointR2
open scoped BigOperators

private theorem sum_mod_two {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℕ) :
    (∑ x ∈ s, w x) % 2 = (s.filter (fun x => Odd (w x))).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases ho : Odd (w a)
    · rw [Finset.sum_insert ha, Nat.add_mod, ih]
      rw [Finset.filter_insert, if_pos ho, Finset.card_insert_of_notMem
        (fun h => ha (Finset.mem_filter.mp h).1)]
      rw [Nat.odd_iff.mp ho, Nat.add_mod]
      omega
    · have he : w a % 2 = 0 := by
        have hm := Nat.mod_lt (w a) (by omega : 0 < 2)
        have hn : w a % 2 ≠ 1 := by simpa only [Nat.odd_iff] using ho
        omega
      rw [Finset.sum_insert ha, Nat.add_mod, ih]
      rw [Finset.filter_insert, if_neg ho, he]
      simp

theorem exists_fixed_odd_weight {G α : Type*} [Group G] [MulAction G α]
    [Fintype α] (hG : IsPGroup 2 G) (w : α → ℕ)
    (hinvariant : ∀ (g : G) (x : α), w (g • x) = w x)
    (hodd : Odd (∑ x, w x)) :
    ∃ x, Odd (w x) ∧ ∀ g : G, g • x = x := by
  classical
  let S := {x : α // Odd (w x)}
  letI : MulAction G S := {
    smul := fun g x => ⟨g • x.val, by rw [hinvariant]; exact x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.val) }
  have hc : Odd (Nat.card S) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Nat.odd_iff.mpr
    rw [← sum_mod_two Finset.univ w]
    exact Nat.odd_iff.mp hodd
  obtain ⟨x, hx⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card S
    (by simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using hc)
  exact ⟨x.val, x.property, fun g => congrArg Subtype.val
    (MulAction.mem_fixedPoints.mp hx g)⟩

end Feit.OddWeightedFixedPointR2
