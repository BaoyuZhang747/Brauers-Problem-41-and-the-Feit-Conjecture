import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Actual Young diagrams for the staircase-allocation argument. Coordinates
are zero-based. A staircase has the literal cells i+j<a; its prescribed
residual deletes the upper-right corner (0,a-1). Row and transpose calculations
are proved from these cells, as are the actual skew-diagram cardinalities. -/

namespace Feit.StaircaseYoungDiagramsR2

open scoped BigOperators

def staircase (a : ℕ) : YoungDiagram where
  cells := (Finset.range a ×ˢ Finset.range a).filter (fun c => c.1 + c.2 < a)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨x, y⟩ ⟨hxi, hyj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
    omega

@[simp] theorem mem_staircase (a i j : ℕ) : (i, j) ∈ staircase a ↔ i + j < a := by
  change (i, j) ∈ (Finset.range a ×ˢ Finset.range a).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

@[simp] theorem staircase_transpose (a : ℕ) : (staircase a).transpose = staircase a := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp only [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_staircase]
  omega

@[simp] theorem staircase_rowLen (a i : ℕ) : (staircase a).rowLen i = a - i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_staircase]
  omega

/-- The literal residual (a-1,a-1,a-2,...,1), including the empty case a=0. -/
def residual (a : ℕ) : YoungDiagram where
  cells := (staircase a).cells.filter (fun c => c.2 + 1 < a)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨x, y⟩ ⟨hxi, hyj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells,
      mem_staircase] at h ⊢
    omega

@[simp] theorem mem_residual (a i j : ℕ) :
    (i, j) ∈ residual a ↔ i + j < a ∧ j + 1 < a := by
  change (i, j) ∈ (staircase a).cells.filter _ ↔ _
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_staircase]

theorem residual_le (a : ℕ) : residual a ≤ staircase a := by
  rintro ⟨i, j⟩ h
  exact (mem_staircase a i j).mpr ((mem_residual a i j).mp h).1

@[simp] theorem residual_transpose_rowLen (a i : ℕ) :
    (residual a).transpose.rowLen i = if i + 1 < a then a - i else 0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_transpose]
  simp only [Prod.swap_prod_mk, mem_residual]
  split_ifs <;> omega

/-- Number of boxes in the actual skew diagram. -/
def removed (Λ σ : YoungDiagram) : ℕ := (Λ.cells \ σ.cells).card

/-- The literal vertical-strip condition: at most one removed cell in each row. -/
def VerticalStrip (Λ σ : YoungDiagram) : Prop :=
  σ ≤ Λ ∧ ∀ i j₁ j₂, (i, j₁) ∈ Λ → (i, j₁) ∉ σ →
    (i, j₂) ∈ Λ → (i, j₂) ∉ σ → j₁ = j₂

theorem residual_sdiff (a : ℕ) (ha : 0 < a) :
    (staircase a).cells \ (residual a).cells = {(0, a - 1)} := by
  ext ⟨i, j⟩
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_staircase, mem_residual,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

@[simp] theorem removed_residual (a : ℕ) (ha : 0 < a) :
    removed (staircase a) (residual a) = 1 := by
  rw [removed, residual_sdiff a ha, Finset.card_singleton]

theorem residual_vertical (a : ℕ) : VerticalStrip (staircase a) (residual a) := by
  refine ⟨residual_le a, ?_⟩
  intro i j₁ j₂ h₁ h₁' h₂ h₂'
  simp only [mem_staircase, mem_residual] at h₁ h₁' h₂ h₂'
  omega

theorem card_add_removed {Λ σ : YoungDiagram} (h : σ ≤ Λ) :
    σ.card + removed Λ σ = Λ.card := by
  simpa only [removed, Nat.add_comm] using Finset.card_sdiff_add_card_eq_card h

theorem residual_card_add_one (a : ℕ) (ha : 0 < a) :
    (residual a).card + 1 = (staircase a).card := by
  simpa only [removed_residual a ha] using card_add_removed (residual_le a)

theorem card_eq_sum_columns (σ : YoungDiagram) (a : ℕ)
    (hwidth : ∀ c ∈ σ, c.2 < a) :
    σ.card = ∑ i ∈ Finset.range a, σ.transpose.rowLen i := by
  have hc := Finset.card_eq_sum_card_fiberwise
    (f := fun c : ℕ × ℕ => c.2) (s := σ.cells) (t := Finset.range a)
    (by intro c hc; exact Finset.mem_range.mpr (hwidth c hc))
  simpa only [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_eq_card, YoungDiagram.col]
    using hc

theorem columns_card_of_le_staircase {σ : YoungDiagram} {b a : ℕ}
    (hσ : σ ≤ staircase b) (hba : b ≤ a) :
    σ.card = ∑ i ∈ Finset.range a, σ.transpose.rowLen i := by
  apply card_eq_sum_columns
  rintro ⟨i, j⟩ hc
  have h := (mem_staircase b i j).mp (hσ hc)
  omega

theorem residual_columns_card (a : ℕ) :
    (residual a).card = ∑ i ∈ Finset.range (a - 1), (residual a).transpose.rowLen i := by
  apply card_eq_sum_columns
  rintro ⟨i, j⟩ hc
  have h := (mem_residual a i j).mp hc
  omega

/-- Usual dominance expressed on zero-padded partition parts. Equal total
size is proved separately in the allocation argument, not built in as a premise. -/
def DominatesParts (p q : ℕ → ℕ) : Prop :=
  ∀ n, ∑ i ∈ Finset.range n, q i ≤ ∑ i ∈ Finset.range n, p i

theorem last_part_zero_of_equal_size_and_dominance (p q : ℕ → ℕ) (a : ℕ)
    (ha : 0 < a)
    (hsize : ∑ i ∈ Finset.range a, p i = ∑ i ∈ Finset.range (a - 1), q i)
    (hdom : DominatesParts p q) : p (a - 1) = 0 := by
  have hd := hdom (a - 1)
  have hs := Finset.sum_range_succ p (a - 1)
  have haa : a - 1 + 1 = a := by omega
  rw [haa] at hs
  omega

end Feit.StaircaseYoungDiagramsR2
