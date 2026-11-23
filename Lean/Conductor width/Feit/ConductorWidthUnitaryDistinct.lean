import Feit.ConductorWidthUnitarySylow

/-! Distinct admissible parameters give genuinely nonisomorphic SU3
groups. The proof compares their proved orders, without classification. -/

namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg

theorem unitary_order_strictMono {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    a ^ 3 * (a ^ 3 + 1) * (a ^ 2 - 1) <
      b ^ 3 * (b ^ 3 + 1) * (b ^ 2 - 1) := by
  have h3 : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hab (by decide)
  have h2 : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by decide)
  have hapos : 0 < a ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have habpow : a ^ 2 - 1 ≤ b ^ 2 - 1 := Nat.sub_le_sub_right h2.le 1
  have hf : a ^ 3 * (a ^ 3 + 1) < b ^ 3 * (b ^ 3 + 1) := by
    calc
      _ < b ^ 3 * (a ^ 3 + 1) := Nat.mul_lt_mul_of_pos_right h3 (Nat.succ_pos _)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right h3.le 1)
  exact mul_lt_mul hf habpow hapos (Nat.zero_le _)

theorem no_equiv_of_ne {q r : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hq : Admissible q) (hr : Admissible r) (hne : q ≠ r) :
    ¬ Nonempty (SU3 q ≃* SU3 r) := by
  rintro ⟨e⟩
  have he := Nat.card_congr e.toEquiv
  rw [original_SU3_card q hq, original_SU3_card r hr] at he
  rcases lt_or_gt_of_ne hne with h | h
  · exact (unitary_order_strictMono (admissible_ge_three hq) h).ne he
  · exact (unitary_order_strictMono (admissible_ge_three hr) h).ne he.symm

theorem pairwise_nonisomorphic {I : Type*} (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (hp : ∀ i, Admissible (p i)) (hinj : Function.Injective p) :
    Pairwise (fun i j => ¬ Nonempty (SU3 (p i) ≃* SU3 (p j))) := by
  intro i j hij
  exact no_equiv_of_ne (hp i) (hp j) (fun h => hij (hinj h))

end Feit.ConductorWidthUnitary
