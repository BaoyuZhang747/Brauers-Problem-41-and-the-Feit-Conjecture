import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The original two-strip row calculation for the odd-D outside and toral
staircases. There are n+1 rows, each strip removes at most one cell per row,
and the bottom row has only one cell. Removing 2*n+1 cells saturates every
upper row. The actual Young-diagram interpretation is recorded separately. -/

namespace Feit.StaircaseTwoStripRigidityR52

open scoped BigOperators

theorem row_removal_rigidity (n : ℕ) (d e : Fin (n + 1) → ℕ)
    (hd : ∀ i, d i ≤ 1) (he : ∀ i, e i ≤ 1)
    (hlast : d (Fin.last n) + e (Fin.last n) ≤ 1)
    (htotal : (∑ i, d i) + (∑ i, e i) = 2 * n + 1) :
    (∀ i, i ≠ Fin.last n → d i = 1 ∧ e i = 1) ∧
      ((d (Fin.last n) = 1 ∧ e (Fin.last n) = 0) ∨
       (d (Fin.last n) = 0 ∧ e (Fin.last n) = 1)) := by
  classical
  let cap : Fin (n + 1) → ℕ := fun i => if i = Fin.last n then 1 else 2
  have hcap (i : Fin (n + 1)) : d i + e i ≤ cap i := by
    dsimp [cap]
    split_ifs with hi
    · subst i
      exact hlast
    · have := hd i
      have := he i
      omega
  have hcapsum : ∑ i, cap i = 2 * n + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [cap, Nat.mul_comm]
  have heq (i : Fin (n + 1)) : d i + e i = cap i := by
    by_contra hn
    have hi : d i + e i < cap i := lt_of_le_of_ne (hcap i) hn
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (fun j _ => hcap j) ⟨i, Finset.mem_univ i, hi⟩
    rw [Finset.sum_add_distrib, htotal, hcapsum] at hlt
    exact (lt_irrefl _ hlt)
  constructor
  · intro i hi
    have h := heq i
    simp only [cap, if_neg hi] at h
    have := hd i
    have := he i
    omega
  · have h := heq (Fin.last n)
    simp only [cap, if_pos rfl] at h
    omega

theorem two_strip_residual_rows (n : ℕ) (d e middle final : Fin (n + 1) → ℕ)
    (hd : ∀ i, d i ≤ 1) (he : ∀ i, e i ≤ 1)
    (hfirst : ∀ i, middle i + d i = n + 1 - i.val)
    (hsecond : ∀ i, final i + e i = middle i)
    (htotal : (∑ i, d i) + (∑ i, e i) = 2 * n + 1) :
    (∀ i, final i = n - 1 - i.val) ∧
    ((∀ i, middle i = n - i.val) ∨
     (∀ i, middle i = if i = Fin.last n then 1 else n - i.val)) := by
  classical
  have hlast : d (Fin.last n) + e (Fin.last n) ≤ 1 := by
    have h₁ := hfirst (Fin.last n)
    have h₂ := hsecond (Fin.last n)
    simp only [Fin.val_last] at h₁
    omega
  obtain ⟨hupper, hbottom⟩ := row_removal_rigidity n d e hd he hlast htotal
  constructor
  · intro i
    have h₁ := hfirst i
    have h₂ := hsecond i
    by_cases hi : i = Fin.last n
    · subst i
      simp only [Fin.val_last] at h₁ ⊢
      rcases hbottom with h | h <;> omega
    · have hv : i.val < n := by
        have hil := i.isLt
        have hine : i.val ≠ n := by
          intro hv
          apply hi
          exact Fin.ext hv
        omega
      obtain ⟨hdi, hei⟩ := hupper i hi
      omega
  · rcases hbottom with hbottom | hbottom
    · left
      intro i
      have h := hfirst i
      by_cases hi : i = Fin.last n
      · subst i
        simp only [Fin.val_last] at h ⊢
        omega
      · obtain ⟨hdi, _⟩ := hupper i hi
        have := i.isLt
        omega
    · right
      intro i
      have h := hfirst i
      by_cases hi : i = Fin.last n
      · subst i
        simp [Fin.val_last] at h ⊢
        omega
      · simp only [if_neg hi]
        obtain ⟨hdi, _⟩ := hupper i hi
        have := i.isLt
        omega

end Feit.StaircaseTwoStripRigidityR52
