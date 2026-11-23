import Feit.TwoInvolutionAlternatingCollisionR17

/-! Unequal alternating words below the actual product order cannot agree.
The odd case uses conjugation and nonidentity of the two involutions; no
presentation, global word-minimality or braid relation is assumed. -/
noncomputable section
namespace Feit.TwoInvolutionAlternatingNormalFormsR17
open CoxeterHeckePresentationR2 TwoInvolutionAlternatingCollisionR17

variable {H : Type*} [Group H]

theorem odd_product_ne_one (s t : H) (hs : s * s = 1) (ht : t * t = 1)
    (hs0 : s ≠ 1) (ht0 : t ≠ 1) (k : ℕ) : t * (s * t) ^ k ≠ 1 := by
  induction k generalizing s t with
  | zero => simpa only [pow_zero, mul_one] using ht0
  | succ k ih =>
    intro h
    apply ih t s ht hs ht0 hs0
    apply (mul_left_cancel_iff (a := t)).mp
    apply (mul_right_cancel_iff (a := t)).mp
    have he : t * (s * (t * s) ^ k) * t = t * (s * t) ^ (k + 1) := by
      rw [← mul_pow_mul, pow_succ]
      simp only [mul_assoc]
    simpa only [mul_one, ht] using he.trans h

theorem alternating_ne_one_of_le_order (s t : H)
    (hs : s * s = 1) (ht : t * t = 1) (hs0 : s ≠ 1) (ht0 : t ≠ 1)
    (n : ℕ) (hn : 0 < n) (hm : n ≤ orderOf (s * t)) :
    word id (CoxeterSystem.alternatingWord s t n) ≠ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [alternating_even]
    intro he
    have hk : 0 < k := by omega
    have hp := orderOf_le_of_pow_eq_one hk he
    omega
  · rw [alternating_odd]
    exact odd_product_ne_one s t hs ht hs0 ht0 k

theorem alternating_ne_shorter_same (s t : H)
    (hs : s * s = 1) (ht : t * t = 1) (hs0 : s ≠ 1) (ht0 : t ≠ 1)
    (n k : ℕ) (hk : k < n) (hm : n ≤ orderOf (s * t)) :
    word id (CoxeterSystem.alternatingWord s t n) ≠
      word id (CoxeterSystem.alternatingWord s t k) := by
  induction k generalizing s t n with
  | zero =>
    simpa only [CoxeterSystem.alternatingWord, word, List.map_nil, List.prod_nil] using
      alternating_ne_one_of_le_order s t hs ht hs0 ht0 n hk hm
  | succ k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    intro he
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ] at he
    simp only [word, List.map_concat, List.prod_concat, id_eq] at he
    have hvalue : word id (CoxeterSystem.alternatingWord t s n) =
        word id (CoxeterSystem.alternatingWord t s k) := mul_right_cancel he
    have horder : orderOf (t * s) = orderOf (s * t) := by
      rw [reverse_product_eq_inv s t hs ht, orderOf_inv]
    exact ih t s ht hs ht0 hs0 n (by omega) (by omega) hvalue

theorem alternating_ne_shorter_opposite (s t : H)
    (hs : s * s = 1) (ht : t * t = 1) (hs0 : s ≠ 1) (ht0 : t ≠ 1)
    (n k : ℕ) (hk : k < n) (hm : n ≤ orderOf (s * t)) :
    word id (CoxeterSystem.alternatingWord s t n) ≠
      word id (CoxeterSystem.alternatingWord t s k) := by
  intro he
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [alternating_even, alternating_even, reverse_product_eq_inv s t hs ht,
        inv_pow] at he
      have hp : (s * t) ^ (a + b) = 1 := by
        rw [pow_add, he, inv_mul_cancel]
      have ho := orderOf_le_of_pow_eq_one (show 0 < a + b by omega) hp
      omega
    · rw [alternating_even, alternating_odd, reverse_product_eq_inv s t hs ht,
        inv_pow] at he
      have hp : (s * t) ^ (a + b) = s := by
        rw [pow_add, he, mul_assoc, inv_mul_cancel, mul_one]
      apply odd_product_ne_one s t hs ht hs0 ht0 (a + b + 1)
      rw [pow_succ, hp]
      calc
        t * (s * (s * t)) = t * ((s * s) * t) := by simp only [mul_assoc]
        _ = 1 := by rw [hs, one_mul, ht]
  · obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [alternating_odd, alternating_even, reverse_product_eq_inv s t hs ht,
        inv_pow] at he
      apply odd_product_ne_one s t hs ht hs0 ht0 (a + b)
      rw [pow_add, ← mul_assoc, he, inv_mul_cancel]
    · rw [alternating_odd, alternating_odd, reverse_product_eq_inv s t hs ht,
        inv_pow] at he
      have he' : (s * t) ^ (a + 1) = ((s * t) ^ b)⁻¹ := by
        have hleft := congrArg (fun x : H => s * x) he
        simpa only [← mul_assoc, hs, one_mul, ← pow_succ'] using hleft
      have hp : (s * t) ^ (a + 1 + b) = 1 := by
        rw [pow_add, he', inv_mul_cancel]
      have ho := orderOf_le_of_pow_eq_one (show 0 < a + 1 + b by omega) hp
      omega

theorem alternating_ne_shorter (s t : H)
    (hs : s * s = 1) (ht : t * t = 1) (hs0 : s ≠ 1) (ht0 : t ≠ 1)
    (n k : ℕ) (hk : k < n) (hm : n ≤ orderOf (s * t)) :
    word id (CoxeterSystem.alternatingWord s t n) ≠
        word id (CoxeterSystem.alternatingWord s t k) ∧
      word id (CoxeterSystem.alternatingWord s t n) ≠
        word id (CoxeterSystem.alternatingWord t s k) :=
  ⟨alternating_ne_shorter_same s t hs ht hs0 ht0 n k hk hm,
    alternating_ne_shorter_opposite s t hs ht hs0 ht0 n k hk hm⟩

end Feit.TwoInvolutionAlternatingNormalFormsR17
