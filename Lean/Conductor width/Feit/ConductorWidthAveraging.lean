import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.ByContra

/-! Strict averaging and the sharp logarithmic bound for finite tests. -/

namespace Feit.ConductorWidth

open scoped BigOperators Classical

theorem log2_step {r n : ℕ} (h : 2 * r < n) :
    Nat.log2 (r + 1) + 1 ≤ Nat.log2 (n + 1) := by
  simp only [Nat.log2_eq_log_two]
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  have hp : 2 ^ Nat.log 2 (r + 1) ≤ r + 1 := Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ]
  omega

/-- Each choice has a set of missed tests. If any nonempty remaining set
admits a choice missing strictly less than half, its tests can all be covered
within the sharp logarithmic bound, including the empty set. -/
theorem cover_by_strict_halving {T C : Type*} (s : Finset T) (covers : C → T → Prop)
    (step : ∀ r : Finset T, r ⊆ s → r.Nonempty →
      ∃ c : C, 2 * (r.filter (fun t => ¬ covers c t)).card < r.card) :
    ∃ cs : List C, cs.length ≤ Nat.log2 (s.card + 1) ∧
      ∀ t ∈ s, ∃ c ∈ cs, covers c t := by
  classical
  suffices aux : ∀ n (r : Finset T), r.card = n →
      (∀ q : Finset T, q ⊆ r → q.Nonempty →
        ∃ c : C, 2 * (q.filter (fun t => ¬ covers c t)).card < q.card) →
      ∃ cs : List C, cs.length ≤ Nat.log2 (r.card + 1) ∧
        ∀ t ∈ r, ∃ c ∈ cs, covers c t by
    exact aux s.card s rfl step
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro s hs step
      by_cases he : s = ∅
      · subst s
        exact ⟨[], by simp, by simp⟩
      obtain ⟨c, hc⟩ := step s (fun _ h => h) (Finset.nonempty_iff_ne_empty.mpr he)
      let r := s.filter (fun t => ¬ covers c t)
      have hrs : r ⊆ s := Finset.filter_subset _ _
      have hrn : r.card < n := by dsimp only [r]; omega
      obtain ⟨cs, hlen, hcover⟩ := ih r.card hrn r rfl
        (fun q hq hne => step q (hq.trans hrs) hne)
      refine ⟨c :: cs, ?_, ?_⟩
      · simp only [List.length_cons]
        exact (Nat.add_le_add_right hlen 1).trans (log2_step hc)
      · intro t ht
        by_cases hct : covers c t
        · exact ⟨c, by simp, hct⟩
        obtain ⟨d, hd, hdt⟩ := hcover t (Finset.mem_filter.mpr ⟨ht, hct⟩)
        exact ⟨d, List.mem_cons_of_mem c hd, hdt⟩

/-- Double-count the pairs consisting of a choice and a missed test. -/
theorem missing_sum {T C : Type*} [Fintype C] (s : Finset T) (bad : C → T → Prop) :
    (∑ c : C, (s.filter (bad c)).card) =
      ∑ t ∈ s, (Finset.univ.filter (fun c : C => bad c t)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- If at most half the choices miss each test, and a single choice misses
every test, some choice misses strictly less than half of every nonempty
selected collection of tests. The strictness is what yields log2(t+1). -/
theorem strict_average {T C : Type*} [Fintype C] (s : Finset T)
    (bad : C → T → Prop) (identity : C)
    (hidentity : ∀ t ∈ s, bad identity t)
    (hhalf : ∀ t ∈ s, 2 * (Finset.univ.filter (fun c : C => bad c t)).card ≤ Fintype.card C)
    (hs : s.Nonempty) :
    ∃ c : C, 2 * (s.filter (bad c)).card < s.card := by
  classical
  by_contra! hall
  have hic : (s.filter (bad identity)).card = s.card := by
    congr 1
    exact Finset.filter_eq_self.mpr hidentity
  have hlo : Fintype.card C * s.card < ∑ c : C, 2 * (s.filter (bad c)).card := by
    calc
      Fintype.card C * s.card = ∑ _c : C, s.card := by simp
      _ < _ := Finset.sum_lt_sum (fun c _ => hall c)
        ⟨identity, Finset.mem_univ _, by rw [hic]; have := hs.card_pos; omega⟩
  have hhi : (∑ c : C, 2 * (s.filter (bad c)).card) ≤ Fintype.card C * s.card := by
    calc
      _ = 2 * ∑ c : C, (s.filter (bad c)).card := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ t ∈ s, (Finset.univ.filter (fun c : C => bad c t)).card := by
        rw [missing_sum]
      _ = ∑ t ∈ s, 2 * (Finset.univ.filter (fun c : C => bad c t)).card := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _t ∈ s, Fintype.card C := Finset.sum_le_sum hhalf
      _ = Fintype.card C * s.card := by simp [Nat.mul_comm]
  exact hlo.not_ge hhi

end Feit.ConductorWidth
