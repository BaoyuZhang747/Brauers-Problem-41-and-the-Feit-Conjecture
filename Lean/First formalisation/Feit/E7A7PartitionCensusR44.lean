import Feit.PartitionShapeEquivalenceR3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The literal A7 partition census, needed for the two original E7 A7
rational forms. Exhaustivity is proved from decreasing rows of sum eight,
using the existing partition/shape equivalence. The finite generator that
wrote this list is not trusted: Lean checks every row and the exhaustion.
No character classification, extension or whole-series conclusion is claimed
without its separate exact original-character labelling input. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E7A7PartitionCensusR44
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3 FiniteHomogeneousSymmetricR3

/- Each finite row deduction is separate so the default 200k elaboration
budget applies independently. The list and logical case split are unchanged. -/
private def rows : Finset (Fin 8 → Fin 9) :=
    {![8, 0, 0, 0, 0, 0, 0, 0],
     ![7, 1, 0, 0, 0, 0, 0, 0],
     ![6, 2, 0, 0, 0, 0, 0, 0],
     ![6, 1, 1, 0, 0, 0, 0, 0],
     ![5, 3, 0, 0, 0, 0, 0, 0],
     ![5, 2, 1, 0, 0, 0, 0, 0],
     ![5, 1, 1, 1, 0, 0, 0, 0],
     ![4, 4, 0, 0, 0, 0, 0, 0],
     ![4, 3, 1, 0, 0, 0, 0, 0],
     ![4, 2, 2, 0, 0, 0, 0, 0],
     ![4, 2, 1, 1, 0, 0, 0, 0],
     ![4, 1, 1, 1, 1, 0, 0, 0],
     ![3, 3, 2, 0, 0, 0, 0, 0],
     ![3, 3, 1, 1, 0, 0, 0, 0],
     ![3, 2, 2, 1, 0, 0, 0, 0],
     ![3, 2, 1, 1, 1, 0, 0, 0],
     ![3, 1, 1, 1, 1, 1, 0, 0],
     ![2, 2, 2, 2, 0, 0, 0, 0],
     ![2, 2, 2, 1, 1, 0, 0, 0],
     ![2, 2, 1, 1, 1, 1, 0, 0],
     ![2, 1, 1, 1, 1, 1, 1, 0],
     ![1, 1, 1, 1, 1, 1, 1, 1]}

private theorem prefix_cases (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8) :
    (v 0).val = 8 ∨ (v 0).val = 7 ∨ ((v 0).val = 6 ∧ (v 1).val = 2) ∨ ((v 0).val = 6 ∧ (v 1).val = 1) ∨ ((v 0).val = 5 ∧ (v 1).val = 3) ∨ ((v 0).val = 5 ∧ (v 1).val = 2) ∨ ((v 0).val = 5 ∧ (v 1).val = 1) ∨ ((v 0).val = 4 ∧ (v 1).val = 4) ∨ ((v 0).val = 4 ∧ (v 1).val = 3) ∨ ((v 0).val = 4 ∧ (v 1).val = 2 ∧ (v 2).val = 2) ∨ ((v 0).val = 4 ∧ (v 1).val = 2 ∧ (v 2).val = 1) ∨ ((v 0).val = 4 ∧ (v 1).val = 1) ∨ ((v 0).val = 3 ∧ (v 1).val = 3 ∧ (v 2).val = 2) ∨ ((v 0).val = 3 ∧ (v 1).val = 3 ∧ (v 2).val = 1) ∨ ((v 0).val = 3 ∧ (v 1).val = 2 ∧ (v 2).val = 2) ∨ ((v 0).val = 3 ∧ (v 1).val = 2 ∧ (v 2).val = 1) ∨ ((v 0).val = 3 ∧ (v 1).val = 1) ∨ ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 2 ∧ (v 3).val = 2) ∨ ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 2 ∧ (v 3).val = 1) ∨ ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 1) ∨ ((v 0).val = 2 ∧ (v 1).val = 1) ∨ (v 0).val = 1 := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  by_cases h0_8 : (v 0).val = 8
  · exact Or.inl (by omega)
  by_cases h0_7 : (v 0).val = 7
  · exact Or.inr (Or.inl (by omega))
  by_cases h0_6 : (v 0).val = 6
  · by_cases h1_2 : (v 1).val = 2
    · exact Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩))))
  by_cases h0_5 : (v 0).val = 5
  · by_cases h1_3 : (v 1).val = 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩)))))
    by_cases h1_2 : (v 1).val = 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩))))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩)))))))
  by_cases h0_4 : (v 0).val = 4
  · by_cases h1_4 : (v 1).val = 4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩))))))))
    by_cases h1_3 : (v 1).val = 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩)))))))))
    by_cases h1_2 : (v 1).val = 2
    · by_cases h2_2 : (v 2).val = 2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))))))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩))))))))))))
  by_cases h0_3 : (v 0).val = 3
  · by_cases h1_3 : (v 1).val = 3
    · by_cases h2_2 : (v 2).val = 2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))))))))))
    by_cases h1_2 : (v 1).val = 2
    · by_cases h2_2 : (v 2).val = 2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))))))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))))))))))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩)))))))))))))))))
  by_cases h0_2 : (v 0).val = 2
  · by_cases h1_2 : (v 1).val = 2
    · by_cases h2_2 : (v 2).val = 2
      · by_cases h3_2 : (v 3).val = 2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega, by omega⟩))))))))))))))))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega, by omega⟩)))))))))))))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))))))))))))))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega⟩)))))))))))))))))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))))))))

private theorem row_eq_0 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : (v 0).val = 8) : v = ![8, 0, 0, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 8; omega
  · change (v 1).val = 0; omega
  · change (v 2).val = 0; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_1 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : (v 0).val = 7) : v = ![7, 1, 0, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 7; omega
  · change (v 1).val = 1; omega
  · change (v 2).val = 0; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_2 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 6 ∧ (v 1).val = 2)) : v = ![6, 2, 0, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 6; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 0; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_3 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 6 ∧ (v 1).val = 1)) : v = ![6, 1, 1, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 6; omega
  · change (v 1).val = 1; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_4 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 5 ∧ (v 1).val = 3)) : v = ![5, 3, 0, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 5; omega
  · change (v 1).val = 3; omega
  · change (v 2).val = 0; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_5 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 5 ∧ (v 1).val = 2)) : v = ![5, 2, 1, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 5; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_6 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 5 ∧ (v 1).val = 1)) : v = ![5, 1, 1, 1, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 5; omega
  · change (v 1).val = 1; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_7 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 4 ∧ (v 1).val = 4)) : v = ![4, 4, 0, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 4; omega
  · change (v 1).val = 4; omega
  · change (v 2).val = 0; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_8 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 4 ∧ (v 1).val = 3)) : v = ![4, 3, 1, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 4; omega
  · change (v 1).val = 3; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_9 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 4 ∧ (v 1).val = 2 ∧ (v 2).val = 2)) : v = ![4, 2, 2, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 4; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 2; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_10 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 4 ∧ (v 1).val = 2 ∧ (v 2).val = 1)) : v = ![4, 2, 1, 1, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 4; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_11 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 4 ∧ (v 1).val = 1)) : v = ![4, 1, 1, 1, 1, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 4; omega
  · change (v 1).val = 1; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 1; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_12 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 3 ∧ (v 1).val = 3 ∧ (v 2).val = 2)) : v = ![3, 3, 2, 0, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 3; omega
  · change (v 1).val = 3; omega
  · change (v 2).val = 2; omega
  · change (v 3).val = 0; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_13 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 3 ∧ (v 1).val = 3 ∧ (v 2).val = 1)) : v = ![3, 3, 1, 1, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 3; omega
  · change (v 1).val = 3; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_14 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 3 ∧ (v 1).val = 2 ∧ (v 2).val = 2)) : v = ![3, 2, 2, 1, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 3; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 2; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_15 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 3 ∧ (v 1).val = 2 ∧ (v 2).val = 1)) : v = ![3, 2, 1, 1, 1, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 3; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 1; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_16 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 3 ∧ (v 1).val = 1)) : v = ![3, 1, 1, 1, 1, 1, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 3; omega
  · change (v 1).val = 1; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 1; omega
  · change (v 5).val = 1; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_17 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 2 ∧ (v 3).val = 2)) : v = ![2, 2, 2, 2, 0, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 2; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 2; omega
  · change (v 3).val = 2; omega
  · change (v 4).val = 0; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_18 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 2 ∧ (v 3).val = 1)) : v = ![2, 2, 2, 1, 1, 0, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 2; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 2; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 1; omega
  · change (v 5).val = 0; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_19 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 2 ∧ (v 1).val = 2 ∧ (v 2).val = 1)) : v = ![2, 2, 1, 1, 1, 1, 0, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 2; omega
  · change (v 1).val = 2; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 1; omega
  · change (v 5).val = 1; omega
  · change (v 6).val = 0; omega
  · change (v 7).val = 0; omega

private theorem row_eq_20 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : ((v 0).val = 2 ∧ (v 1).val = 1)) : v = ![2, 1, 1, 1, 1, 1, 1, 0] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 2; omega
  · change (v 1).val = 1; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 1; omega
  · change (v 5).val = 1; omega
  · change (v 6).val = 1; omega
  · change (v 7).val = 0; omega

private theorem row_eq_21 (v : Fin 8 → Fin 9)
    (hm : Antitone v) (hs : ∑ i, (v i).val = 8)
    (h : (v 0).val = 1) : v = ![1, 1, 1, 1, 1, 1, 1, 1] := by
  have h01 : (v 1).val ≤ (v 0).val := hm (by decide : (0 : Fin 8) ≤ 1)
  have h12 : (v 2).val ≤ (v 1).val := hm (by decide : (1 : Fin 8) ≤ 2)
  have h23 : (v 3).val ≤ (v 2).val := hm (by decide : (2 : Fin 8) ≤ 3)
  have h34 : (v 4).val ≤ (v 3).val := hm (by decide : (3 : Fin 8) ≤ 4)
  have h45 : (v 5).val ≤ (v 4).val := hm (by decide : (4 : Fin 8) ≤ 5)
  have h56 : (v 6).val ≤ (v 5).val := hm (by decide : (5 : Fin 8) ≤ 6)
  have h67 : (v 7).val ≤ (v 6).val := hm (by decide : (6 : Fin 8) ≤ 7)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + ((v 4).val + ((v 5).val + ((v 6).val + ((v 7).val))))))) = 8 at hs
  funext i
  fin_cases i <;> apply Fin.ext
  · change (v 0).val = 1; omega
  · change (v 1).val = 1; omega
  · change (v 2).val = 1; omega
  · change (v 3).val = 1; omega
  · change (v 4).val = 1; omega
  · change (v 5).val = 1; omega
  · change (v 6).val = 1; omega
  · change (v 7).val = 1; omega

theorem partition_eight_card : Fintype.card (PartitionOf 8) = 22 := by
  classical
  have hrows (v : Fin 8 → Fin 9) : v ∈ rows ↔
      Antitone v ∧ ∑ i, (v i).val = 8 := by
    constructor
    · intro hv
      simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨hm, hs⟩
      have hc := prefix_cases v hm hs
      simp only [rows, Finset.mem_insert, Finset.mem_singleton]
      rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (row_eq_0 v hm hs h)
      · exact Or.inr (Or.inl (row_eq_1 v hm hs h))
      · exact Or.inr (Or.inr (Or.inl (row_eq_2 v hm hs h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (row_eq_3 v hm hs h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_4 v hm hs h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_5 v hm hs h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_6 v hm hs h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_7 v hm hs h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_8 v hm hs h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_9 v hm hs h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_10 v hm hs h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_11 v hm hs h))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_12 v hm hs h)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_13 v hm hs h))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_14 v hm hs h)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_15 v hm hs h))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_16 v hm hs h)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_17 v hm hs h))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_18 v hm hs h)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_19 v hm hs h))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (row_eq_20 v hm hs h)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (row_eq_21 v hm hs h)))))))))))))))))))))
  calc
    Fintype.card (PartitionOf 8) = Fintype.card (Shapes 8 8) :=
      Fintype.card_congr (partitionEquiv 8).symm
    _ = rows.card := Fintype.card_of_subtype rows hrows
    _ = 22 := by decide

theorem label_card : Fintype.card (PartitionOf 8 × Fin 2) = 44 := by
  rw [Fintype.card_prod, partition_eight_card, Fintype.card_fin]

theorem two_forms_card : Fintype.card (Fin 2 × (PartitionOf 8 × Fin 2)) = 88 := by
  rw [Fintype.card_prod, Fintype.card_fin, label_card]

/-- Transport only through the published SAME full rational-series bijection. -/
theorem original_series_card {C : Type*} (series : Set C)
    (labels : (PartitionOf 8 × Fin 2) ≃ series) : Nat.card series = 44 := by
  rw [← Nat.card_congr labels, Nat.card_eq_fintype_card]
  exact label_card

/-- Both rational forms, with their exact original labels retained. -/
theorem original_two_forms_card {C : Type*} (series : Set C)
    (labels : (Fin 2 × (PartitionOf 8 × Fin 2)) ≃ series) : Nat.card series = 88 := by
  rw [← Nat.card_congr labels, Nat.card_eq_fintype_card]
  exact two_forms_card

end Feit.E7A7PartitionCensusR44
