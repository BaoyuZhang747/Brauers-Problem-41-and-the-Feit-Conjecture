import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-! The finite order enumeration in the original cubic individual-support
argument. The group-order and cyclotomic inputs remain explicit. No group,
character, support conclusion or Feit condition is assumed here. -/
namespace Feit.E8CubicIndividualOrderArithmeticR51

def DegreeDivisor (d : ℕ) : Prop :=
  d ∣ 2 ∨ d ∣ 8 ∨ d ∣ 12 ∨ d ∣ 14 ∨ d ∣ 18 ∨ d ∣ 20 ∨ d ∣ 24 ∨ d ∣ 30

def ReducedOrder (e : ℕ) : Prop :=
  e = 2 ∨ e = 3 ∨ e = 6 ∨ e = 12 ∨ e = 18

def OriginalOrder (d : ℕ) : Prop :=
  d = 2 ∨ d = 6 ∨ d = 9 ∨ d = 10 ∨ d = 14 ∨ d = 18 ∨ d = 30

instance (d : ℕ) : Decidable (DegreeDivisor d) := by unfold DegreeDivisor; infer_instance
instance (d : ℕ) : Decidable (ReducedOrder d) := by unfold ReducedOrder; infer_instance
instance (d : ℕ) : Decidable (OriginalOrder d) := by unfold OriginalOrder; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem finite_table : ∀ d g : Fin 31,
    DegreeDivisor d.val → g.val ∣ d.val → 0 < g.val → g.val % 2 = 1 →
    (3 ∣ d.val → 3 ∣ g.val) → ReducedOrder (d.val / g.val) →
    OriginalOrder d.val ∧ d.val / g.val ≠ 18 ∧
      (d.val = 9 → g.val = 3) ∧
      (d.val = 10 ∨ d.val = 30 → 5 ∣ g.val) ∧
      (d.val = 14 → 7 ∣ g.val) := by decide

theorem degree_bounds {d : ℕ} (hd : DegreeDivisor d) : 0 < d ∧ d ≤ 30 := by
  have hpos : 0 < d := by
    by_contra h
    have hz : d = 0 := by omega
    subst d
    norm_num [DegreeDivisor] at hd
  refine ⟨hpos, ?_⟩
  rcases hd with h | h | h | h | h | h | h | h
  all_goals have hh := Nat.le_of_dvd (by decide) h; omega

/-- Exact list and the necessary divisibilities for the original odd r. -/
theorem original_order_constraints (d r : ℕ) (hd : DegreeDivisor d)
    (hr : Odd r) (h3 : 3 ∣ r) (he : ReducedOrder (d / Nat.gcd d r)) :
    OriginalOrder d ∧ d / Nat.gcd d r ≠ 18 ∧
      (d = 9 → ¬9 ∣ r) ∧
      (d = 10 ∨ d = 30 → 5 ∣ r) ∧ (d = 14 → 7 ∣ r) := by
  obtain ⟨hdpos, hdbound⟩ := degree_bounds hd
  have hgpos := Nat.gcd_pos_of_pos_left r hdpos
  have hgd := Nat.gcd_dvd_left d r
  have hgr := Nat.gcd_dvd_right d r
  have hgbound : Nat.gcd d r ≤ 30 := (Nat.le_of_dvd hdpos hgd).trans hdbound
  have hrmod : r % 2 = 1 := Nat.odd_iff.mp hr
  have hgmod : Nat.gcd d r % 2 = 1 := by
    by_contra h
    have hz : Nat.gcd d r % 2 = 0 := by omega
    have h2 : 2 ∣ r := (Nat.dvd_of_mod_eq_zero hz).trans hgr
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  have hg3 : 3 ∣ d → 3 ∣ Nat.gcd d r := fun h => Nat.dvd_gcd h h3
  obtain ⟨hlist, h18, h9, h5, h7⟩ :=
    finite_table ⟨d, by omega⟩ ⟨Nat.gcd d r, by omega⟩ hd hgd hgpos hgmod hg3 he
  refine ⟨hlist, h18, ?_, fun h => (h5 h).trans hgr, fun h => (h7 h).trans hgr⟩
  intro hd9 h9r
  have h9d : 9 ∣ d := by rw [hd9]
  have h := Nat.dvd_gcd h9d h9r
  have h9eq : Nat.gcd d r = 3 := h9 hd9
  rw [h9eq] at h
  norm_num at h

/-- The d=9 branch has exactly one factor of three in r, as in the text. -/
theorem nine_exact_three_part (r : ℕ) (hr : Odd r) (h3 : 3 ∣ r)
    (he : ReducedOrder (9 / Nat.gcd 9 r)) : r.factorization 3 = 1 := by
  have hd : DegreeDivisor 9 := by norm_num [DegreeDivisor]
  have hn9 := (original_order_constraints 9 r hd hr h3 he).2.2.1 rfl
  have hr0 : r ≠ 0 := by intro h; subst r; norm_num [Nat.odd_iff] at hr
  have hp : Nat.Prime 3 := by decide
  have hlo := (hp.dvd_iff_one_le_factorization hr0).mp h3
  have hhi : ¬2 ≤ r.factorization 3 := by
    intro h
    exact hn9 (by simpa using (hp.pow_dvd_iff_le_factorization hr0).mpr h)
  omega

/-- Removing the three-primary power retains the stated factors five/seven. -/
theorem divides_prime_to_three_part (a t : ℕ) {l : ℕ}
    (hl : l = 5 ∨ l = 7) (h : l ∣ 3 ^ a * t) : l ∣ t := by
  rcases hl with rfl | rfl
  · exact ((by decide : Nat.Prime 5).dvd_mul.mp h).resolve_left
      (by intro hh; have := (by decide : Nat.Prime 5).dvd_of_dvd_pow hh; norm_num at this)
  · exact ((by decide : Nat.Prime 7).dvd_mul.mp h).resolve_left
      (by intro hh; have := (by decide : Nat.Prime 7).dvd_of_dvd_pow hh; norm_num at this)

end Feit.E8CubicIndividualOrderArithmeticR51
