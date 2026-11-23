import Feit.PartitionShapeEquivalenceR3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! The literal partition labels in the isolated E7 series. The finite census
uses the existing equivalence with padded decreasing rows. No partition count
or classification is an input. The final transport takes only the published
bijection with the full rational Lusztig series, in either rational form. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E7IsolatedPartitionCensusR36
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3 FiniteHomogeneousSymmetricR3

theorem partition_six_card : Fintype.card (PartitionOf 6) = 11 := by
  classical
  let rows : Finset (Fin 6 → Fin 7) :=
    {![6, 0, 0, 0, 0, 0], ![5, 1, 0, 0, 0, 0], ![4, 2, 0, 0, 0, 0], ![4, 1, 1, 0, 0, 0], ![3, 3, 0, 0, 0, 0], ![3, 2, 1, 0, 0, 0], ![3, 1, 1, 1, 0, 0], ![2, 2, 2, 0, 0, 0], ![2, 2, 1, 1, 0, 0], ![2, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1]}
  have hrows (v : Fin 6 → Fin 7) : v ∈ rows ↔
      Antitone v ∧ ∑ i, (v i).val = 6 := by
    constructor
    · intro hv
      simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨hm, hs⟩
      have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 6) ≤ 1)
      have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 6) ≤ 2)
      have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 6) ≤ 3)
      have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 6) ≤ 4)
      have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 6) ≤ 5)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
      change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val))))) = 6 at hs
      have hc : (v 0).val = 6 ∨ (v 0).val = 5 ∨ ((v 0).val = 4 ∧ (v 1).val = 2) ∨ ((v 0).val = 4 ∧ (v 1).val = 1) ∨ ((v 0).val = 3 ∧ (v 1).val = 3) ∨ ((v 0).val = 3 ∧ (v 1).val = 2) ∨ ((v 0).val = 3 ∧ (v 1).val = 1) ∨ ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 2) ∨ ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 1) ∨ ((v 0).val = 2 ∧ (v 1).val = 1) ∨ (v 0).val = 1 := by 
        by_cases h6 : (v 0).val = 6
        · exact Or.inl h6
        apply Or.inr
        by_cases h5 : (v 0).val = 5
        · exact Or.inl h5
        apply Or.inr
        by_cases h4 : (v 0).val = 4
        · by_cases h42 : (v 1).val = 2
          · exact Or.inl ⟨h4, h42⟩
          · exact Or.inr (Or.inl ⟨h4, by omega⟩)
        apply Or.inr
        apply Or.inr
        by_cases h3 : (v 0).val = 3
        · by_cases h33 : (v 1).val = 3
          · exact Or.inl ⟨h3, h33⟩
          · by_cases h32 : (v 1).val = 2
            · exact Or.inr (Or.inl ⟨h3, h32⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩))
        apply Or.inr
        apply Or.inr
        apply Or.inr
        by_cases h2 : (v 0).val = 2
        · by_cases h22 : (v 1).val = 2
          · by_cases h222 : (v 2).val = 2
            · exact Or.inl ⟨h2, h22, h222⟩
            · exact Or.inr (Or.inl ⟨h2, h22, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h2, by omega⟩))
        exact Or.inr (Or.inr (Or.inr (by omega)))
      simp only [rows, Finset.mem_insert, Finset.mem_singleton]
      rcases hc with h | h | h | h | h | h | h | h | h | h | h
      · refine Or.inl ?_
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 6; omega
        · change (v 1).val = 0; omega
        · change (v 2).val = 0; omega
        · change (v 3).val = 0; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inl ?_)
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 5; omega
        · change (v 1).val = 1; omega
        · change (v 2).val = 0; omega
        · change (v 3).val = 0; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inl ?_))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 4; omega
        · change (v 1).val = 2; omega
        · change (v 2).val = 0; omega
        · change (v 3).val = 0; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 4; omega
        · change (v 1).val = 1; omega
        · change (v 2).val = 1; omega
        · change (v 3).val = 0; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 3; omega
        · change (v 1).val = 3; omega
        · change (v 2).val = 0; omega
        · change (v 3).val = 0; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 3; omega
        · change (v 1).val = 2; omega
        · change (v 2).val = 1; omega
        · change (v 3).val = 0; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 3; omega
        · change (v 1).val = 1; omega
        · change (v 2).val = 1; omega
        · change (v 3).val = 1; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 2; omega
        · change (v 1).val = 2; omega
        · change (v 2).val = 2; omega
        · change (v 3).val = 0; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 2; omega
        · change (v 1).val = 2; omega
        · change (v 2).val = 1; omega
        · change (v 3).val = 1; omega
        · change (v 4).val = 0; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 2; omega
        · change (v 1).val = 1; omega
        · change (v 2).val = 1; omega
        · change (v 3).val = 1; omega
        · change (v 4).val = 1; omega
        · change (v 5).val = 0; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 1; omega
        · change (v 1).val = 1; omega
        · change (v 2).val = 1; omega
        · change (v 3).val = 1; omega
        · change (v 4).val = 1; omega
        · change (v 5).val = 1; omega
  calc
    Fintype.card (PartitionOf 6) = Fintype.card (Shapes 6 6) :=
      Fintype.card_congr (partitionEquiv 6).symm
    _ = rows.card := Fintype.card_of_subtype rows hrows
    _ = 11 := by decide

theorem partition_three_card : Fintype.card (PartitionOf 3) = 3 := by
  classical
  let rows : Finset (Fin 3 → Fin 4) :=
    {![3, 0, 0], ![2, 1, 0], ![1, 1, 1]}
  have hrows (v : Fin 3 → Fin 4) : v ∈ rows ↔
      Antitone v ∧ ∑ i, (v i).val = 3 := by
    constructor
    · intro hv
      simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> decide
    · rintro ⟨hm, hs⟩
      have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 3) ≤ 1)
      have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 3) ≤ 2)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
      change (v 0).val + ((v 1).val + ((v 2).val)) = 3 at hs
      have hc : (v 0).val = 3 ∨ (v 0).val = 2 ∨ (v 0).val = 1 := by omega
      simp only [rows, Finset.mem_insert, Finset.mem_singleton]
      rcases hc with h | h | h
      · refine Or.inl ?_
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 3; omega
        · change (v 1).val = 0; omega
        · change (v 2).val = 0; omega
      · refine Or.inr (Or.inl ?_)
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 2; omega
        · change (v 1).val = 1; omega
        · change (v 2).val = 0; omega
      · refine Or.inr (Or.inr (?_))
        funext i
        fin_cases i <;> apply Fin.ext
        · change (v 0).val = 1; omega
        · change (v 1).val = 1; omega
        · change (v 2).val = 1; omega
  calc
    Fintype.card (PartitionOf 3) = Fintype.card (Shapes 3 3) :=
      Fintype.card_congr (partitionEquiv 3).symm
    _ = rows.card := Fintype.card_of_subtype rows hrows
    _ = 3 := by decide

theorem partition_pair_card : Nat.card (PartitionOf 6 × PartitionOf 3) = 33 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, partition_six_card, partition_three_card]

/-- The same full rational series, rather than the index-three covering image. -/
theorem series_card {A : Type*} (series : Set A)
    (labels : (PartitionOf 6 × PartitionOf 3) ≃ series) : Nat.card series = 33 := by
  rw [← Nat.card_congr labels]
  exact partition_pair_card

end Feit.E7IsolatedPartitionCensusR36
