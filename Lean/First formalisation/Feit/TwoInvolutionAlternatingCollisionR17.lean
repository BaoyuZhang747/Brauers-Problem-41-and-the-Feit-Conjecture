import Feit.HeckeProjectiveBraidR17
import Mathlib.GroupTheory.OrderOfElement

/-! The actual first collision between the two alternating words in two
involutions. The order of their product is computed in the original group;
no braid relation, Coxeter presentation or reduced-word claim is assumed. -/
noncomputable section
namespace Feit.TwoInvolutionAlternatingCollisionR17
open CoxeterHeckePresentationR2

variable {H : Type*} [Group H]

theorem alternating_even (s t : H) (k : ℕ) :
    word id (CoxeterSystem.alternatingWord s t (2 * k)) = (s * t) ^ k := by
  induction k with
  | zero => simp [word, CoxeterSystem.alternatingWord]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
    simp only [word, List.map_concat, List.prod_concat, id_eq]
    change (word id (CoxeterSystem.alternatingWord s t (2 * k)) * s) * t =
      (s * t) ^ (k + 1)
    rw [ih, pow_succ, mul_assoc]

theorem alternating_odd (s t : H) (k : ℕ) :
    word id (CoxeterSystem.alternatingWord s t (2 * k + 1)) =
      t * (s * t) ^ k := by
  rw [CoxeterSystem.alternatingWord_succ]
  simp only [word, List.map_concat, List.prod_concat, id_eq]
  change word id (CoxeterSystem.alternatingWord t s (2 * k)) * t = _
  simpa only [id_eq, if_pos (show Even (2 * k) from ⟨k, by omega⟩),
    alternating_even] using HeckeProjectiveBraidR17.alternating_shift id s t (2 * k)

theorem reverse_product_eq_inv (s t : H) (hs : s * s = 1) (ht : t * t = 1) :
    t * s = (s * t)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  calc
    (t * s) * (s * t) = t * (s * s) * t := by simp only [mul_assoc]
    _ = 1 := by rw [hs, mul_one, ht]

theorem alternating_eq_iff_pow_eq_one (s t : H)
    (hs : s * s = 1) (ht : t * t = 1) (n : ℕ) :
    word id (CoxeterSystem.alternatingWord s t n) =
        word id (CoxeterSystem.alternatingWord t s n) ↔
      (s * t) ^ n = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [alternating_even, alternating_even, reverse_product_eq_inv s t hs ht,
      inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, ← two_mul]
  · rw [alternating_odd, alternating_odd, reverse_product_eq_inv s t hs ht, inv_pow]
    have he : (t * (s * t) ^ k = s * ((s * t) ^ k)⁻¹) ↔
        (s * t) ^ (k + 1) = ((s * t) ^ k)⁻¹ := by
      constructor
      · intro h
        have hm := congrArg (fun x : H => s * x) h
        simpa only [← mul_assoc, hs, one_mul, ← pow_succ'] using hm
      · intro h
        apply (mul_left_cancel_iff (a := s)).mp
        simpa only [← mul_assoc, hs, one_mul, ← pow_succ'] using h
    rw [he, eq_inv_iff_mul_eq_one, ← pow_add,
      show k + 1 + k = 2 * k + 1 by omega]

theorem alternating_eq_iff_orderOf_dvd (s t : H)
    (hs : s * s = 1) (ht : t * t = 1) (n : ℕ) :
    word id (CoxeterSystem.alternatingWord s t n) =
        word id (CoxeterSystem.alternatingWord t s n) ↔
      orderOf (s * t) ∣ n :=
  (alternating_eq_iff_pow_eq_one s t hs ht n).trans orderOf_dvd_iff_pow_eq_one.symm

theorem alternating_eq_at_order (s t : H) (hs : s * s = 1) (ht : t * t = 1) :
    word id (CoxeterSystem.alternatingWord s t (orderOf (s * t))) =
      word id (CoxeterSystem.alternatingWord t s (orderOf (s * t))) :=
  (alternating_eq_iff_orderOf_dvd s t hs ht _).mpr dvd_rfl

theorem alternating_ne_below_order (s t : H) (hs : s * s = 1) (ht : t * t = 1)
    (n : ℕ) (hn : 0 < n) (hm : n < orderOf (s * t)) :
    word id (CoxeterSystem.alternatingWord s t n) ≠
      word id (CoxeterSystem.alternatingWord t s n) := by
  intro he
  have hp := (alternating_eq_iff_pow_eq_one s t hs ht n).mp he
  exact (not_le_of_gt hm) (orderOf_le_of_pow_eq_one hn hp)

theorem first_collision [Finite H] (s t : H)
    (hs : s * s = 1) (ht : t * t = 1) (hne : s ≠ t) :
    2 ≤ orderOf (s * t) ∧
    word id (CoxeterSystem.alternatingWord s t (orderOf (s * t))) =
      word id (CoxeterSystem.alternatingWord t s (orderOf (s * t))) ∧
    ∀ n, 0 < n → n < orderOf (s * t) →
      word id (CoxeterSystem.alternatingWord s t n) ≠
        word id (CoxeterSystem.alternatingWord t s n) := by
  have hp := orderOf_pos (s * t)
  have hm : orderOf (s * t) ≠ 1 := by
    intro he
    have hst : s * t = 1 := orderOf_eq_one_iff.mp he
    exact hne ((eq_inv_iff_mul_eq_one.mpr hst).trans (inv_eq_of_mul_eq_one_right ht))
  exact ⟨by omega, alternating_eq_at_order s t hs ht,
    fun n hn hnlt => alternating_ne_below_order s t hs ht n hn hnlt⟩

end Feit.TwoInvolutionAlternatingCollisionR17
