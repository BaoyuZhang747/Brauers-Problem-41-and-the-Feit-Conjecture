import Feit.CenteredJordanSumR2
import Mathlib.Combinatorics.Young.YoungDiagram

/-! The actual rows of a Young diagram as centered Jordan strings. The basis
index is identified with the literal cells, so its cardinality and the sum of
the string lengths are the size of the partition. No partition classification
or choice of a Jordan form is assumed. -/

noncomputable section
namespace Feit.PartitionJordanStringsR3
open scoped BigOperators

variable (μ : YoungDiagram)

abbrev Row := Fin (μ.colLen 0)

def lengths (i : Row μ) : ℕ := μ.rowLen i.val

theorem lengths_positive (i : Row μ) : 0 < lengths μ i :=
  YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)

theorem lengths_antitone : Antitone (lengths μ) := by
  intro i j hij
  exact μ.rowLen_anti i.val j.val hij

def cellsEquiv : CenteredJordanSumR2.Index (lengths μ) ≃ ↥μ.cells where
  toFun x := ⟨(x.1.val, x.2.val), YoungDiagram.mem_iff_lt_rowLen.mpr x.2.isLt⟩
  invFun x := ⟨⟨x.val.1, YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem le_rfl (Nat.zero_le _) x.property)⟩,
    ⟨x.val.2, YoungDiagram.mem_iff_lt_rowLen.mp x.property⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

@[simp] theorem cellsEquiv_apply (x : CenteredJordanSumR2.Index (lengths μ)) :
    (cellsEquiv μ x).val = (x.1.val, x.2.val) := rfl

theorem card_index : Fintype.card (CenteredJordanSumR2.Index (lengths μ)) = μ.card := by
  simpa using Fintype.card_congr (cellsEquiv μ)

theorem sum_lengths : (∑ i, lengths μ i) = μ.card := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using card_index μ

def indexEquivFin : CenteredJordanSumR2.Index (lengths μ) ≃ Fin μ.card :=
  Fintype.equivFinOfCardEq (card_index μ)

def indexEquivOfCard {n : ℕ} (hcard : μ.card = n) :
    CenteredJordanSumR2.Index (lengths μ) ≃ Fin n :=
  (indexEquivFin μ).trans (finCongr hcard)

theorem sum_lengths_of_card {n : ℕ} (hcard : μ.card = n) :
    (∑ i, lengths μ i) = n := (sum_lengths μ).trans hcard

theorem nontrivial_string_iff : (∃ i, 2 ≤ lengths μ i) ↔ 2 ≤ μ.rowLen 0 := by
  constructor
  · rintro ⟨i, hi⟩
    exact hi.trans (μ.rowLen_anti 0 i.val (Nat.zero_le _))
  · intro h
    have hm : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    exact ⟨⟨0, YoungDiagram.mem_iff_lt_colLen.mp hm⟩, h⟩

/-- All diagrams of one fixed size; the ambient matrix index can therefore be
the same `Fin n` for every member of this type. -/
def PartitionOf (n : ℕ) := {μ : YoungDiagram // μ.card = n}

end Feit.PartitionJordanStringsR3
