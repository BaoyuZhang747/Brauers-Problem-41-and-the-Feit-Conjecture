import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases

/-! The seven-node finite calculation for the original neutral E6 parameter.
Bonnafe's actual Weyl-induced z1 is an automorphism of this affine diagram,
has cube one and sends node0 to node1. We derive its images from those facts.
The same parameter, positive roots, Frobenius and unipotent transport remain
separate source applicability; this file constructs no algebraic group. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Feit.E6ZeroOriginalComponentDiagramR58

/-- The literal affine E6 edges in the published Bourbaki labeling. -/
def adjacent (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
  (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
  (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
  (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)

instance (i j : Fin 7) : Decidable (adjacent i j) := by
  unfold adjacent
  infer_instance

/-- Coherent ordered bases of the three A2 subsystems after deleting node4. -/
def orderedFactor : Fin 3 → Fin 2 → Fin 7 :=
  ![![0, 2], ![1, 3], ![6, 5]]

private theorem neighbor_one (i : Fin 7) : adjacent 1 i ↔ i = 3 := by
  fin_cases i <;> decide

private theorem neighbor_two (i : Fin 7) : adjacent 2 i ↔ i = 0 ∨ i = 4 := by
  fin_cases i <;> decide

private theorem neighbor_three (i : Fin 7) : adjacent 3 i ↔ i = 1 ∨ i = 4 := by
  fin_cases i <;> decide

private theorem neighbor_four (i : Fin 7) : adjacent 4 i ↔ i = 2 ∨ i = 3 ∨ i = 5 := by
  fin_cases i <;> decide

private theorem neighbor_five (i : Fin 7) : adjacent 5 i ↔ i = 4 ∨ i = 6 := by
  fin_cases i <;> decide

/-- The actual generator's permutation follows from its diagram and order data. -/
theorem original_component_node_images (z : Equiv.Perm (Fin 7))
    (hgraph : ∀ i j, adjacent i j → adjacent (z i) (z j))
    (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1) :
    (fun i => z i) = (![1, 6, 3, 5, 4, 2, 0] : Fin 7 → Fin 7) := by
  have h2 : z 2 = 3 := (neighbor_one _).mp (by
    simpa only [hzero] using hgraph 0 2 (by decide))
  have h4 : z 4 = 4 := by
    have h := (neighbor_three _).mp (by
      simpa only [h2] using hgraph 2 4 (by decide))
    rcases h with h | h
    · exact False.elim ((by decide : (4 : Fin 7) ≠ 0)
        (z.injective (h.trans hzero.symm)))
    · exact h
  have h3 : z 3 = 5 := by
    have h := (neighbor_four _).mp (by
      simpa only [h4] using hgraph 4 3 (by decide))
    rcases h with h | h | h
    · have h1 : z 1 = 0 := by
        have k := (neighbor_two _).mp (by
          simpa only [h] using hgraph 3 1 (by decide))
        rcases k with k | k
        · exact k
        · exact False.elim ((by decide : (1 : Fin 7) ≠ 4)
            (z.injective (k.trans h4.symm)))
      have bad : (1 : Fin 7) = 0 := by
        simpa only [hzero, h1] using hcube 0
      exact False.elim ((by decide : (1 : Fin 7) ≠ 0) bad)
    · exact False.elim ((by decide : (3 : Fin 7) ≠ 2)
        (z.injective (h.trans h2.symm)))
    · exact h
  have h1 : z 1 = 6 := by
    have h := (neighbor_five _).mp (by
      simpa only [h3] using hgraph 3 1 (by decide))
    rcases h with h | h
    · exact False.elim ((by decide : (1 : Fin 7) ≠ 4)
        (z.injective (h.trans h4.symm)))
    · exact h
  have h5 : z 5 = 2 := by
    have h := (neighbor_four _).mp (by
      simpa only [h4] using hgraph 4 5 (by decide))
    rcases h with h | h | h
    · exact h
    · exact False.elim ((by decide : (5 : Fin 7) ≠ 2)
        (z.injective (h.trans h2.symm)))
    · exact False.elim ((by decide : (5 : Fin 7) ≠ 3)
        (z.injective (h.trans h3.symm)))
  have h6 : z 6 = 0 := by
    have h := (neighbor_two _).mp (by
      simpa only [h5] using hgraph 5 6 (by decide))
    rcases h with h | h
    · exact h
    · exact False.elim ((by decide : (6 : Fin 7) ≠ 4)
        (z.injective (h.trans h4.symm)))
  funext i
  fin_cases i <;> simp [hzero, h1, h2, h3, h4, h5, h6]

/-- The same generator cycles the three ordered A2 bases without an internal swap. -/
theorem original_component_ordered_factors (z : Equiv.Perm (Fin 7))
    (hgraph : ∀ i j, adjacent i j → adjacent (z i) (z j))
    (hcube : ∀ i, z (z (z i)) = i) (hzero : z 0 = 1)
    (i : Fin 3) (k : Fin 2) :
    z (orderedFactor i k) = orderedFactor (i + 1) k := by
  have h := original_component_node_images z hgraph hcube hzero
  have hz (v : Fin 7) : z v = (![1, 6, 3, 5, 4, 2, 0] : Fin 7 → Fin 7) v :=
    congrFun h v
  rw [hz]
  fin_cases i <;> fin_cases k <;> decide

end Feit.E6ZeroOriginalComponentDiagramR58
