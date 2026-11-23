import Feit.E8InvertedOriginalSupportDistinctR50
import Mathlib.LinearAlgebra.Matrix.Cartan

/-! Literal original D4-to-D5 over-Levi root subsets for e8:inverted-split.
Fin8 index zero is manuscript node one. These are only finite checks of the
same published E8 Cartan entries, not a reconstruction of root systems.
The first D5 is nodes1..5; the second is nodes2..6. Each is one node above
the actual D4 nodes2,3,4,5. Relative distinguished-wall identification and
the standard root-subgroup/Levi dictionary remain precise source bindings.
-/
set_option Elab.async false
namespace Feit.E8InvertedOriginalOverLeviNodesR50

def d4 : Fin 4 → Fin 8 := ![4,3,1,2]
def d5Left : Fin 5 → Fin 8 := ![0,2,3,1,4]
def d5Right : Fin 5 → Fin 8 := ![5,4,3,1,2]

theorem d4_injective : Function.Injective d4 := by decide
theorem d5Left_injective : Function.Injective d5Left := by decide
theorem d5Right_injective : Function.Injective d5Right := by decide

theorem d4_cartan (i j : Fin 4) :
    CartanMatrix.E₈ (d4 i) (d4 j) = CartanMatrix.D 4 i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem d5Left_cartan (i j : Fin 5) :
    CartanMatrix.E₈ (d5Left i) (d5Left j) = CartanMatrix.D 5 i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem d5Right_cartan (i j : Fin 5) :
    CartanMatrix.E₈ (d5Right i) (d5Right j) = CartanMatrix.D 5 i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem d5Left_nodes : Finset.univ.image d5Left =
    insert 0 (Finset.univ.image d4) := by decide

theorem d5Right_nodes : Finset.univ.image d5Right =
    insert 5 (Finset.univ.image d4) := by decide

/-- A single added node leaves no strict intermediate standard subset. -/
theorem one_node_minimal {I : Type*} [DecidableEq I]
    (S U : Finset I) (a : I) (hS : S ⊆ U) (hU : U ⊆ insert a S) :
    U = S ∨ U = insert a S := by
  by_cases ha : a ∈ U
  · exact Or.inr (Finset.Subset.antisymm hU (Finset.insert_subset ha hS))
  · left
    apply Finset.Subset.antisymm _ hS
    intro x hx
    rcases Finset.mem_insert.mp (hU hx) with h | h
    · exact (ha (h ▸ hx)).elim
    · exact h

/-- The original Cartan dictionary transfers these exact checks to its own roots. -/
theorem original_d5_pairings {I : Type*} (simple : Fin 8 → I)
    (pairing : I → I → ℤ)
    (hcartan : ∀ i j, pairing (simple i) (simple j) = CartanMatrix.E₈ i j) :
    (∀ i j, pairing (simple (d5Left i)) (simple (d5Left j)) =
      CartanMatrix.D 5 i j) ∧
    (∀ i j, pairing (simple (d5Right i)) (simple (d5Right j)) =
      CartanMatrix.D 5 i j) := by
  constructor
  · intro i j
    rw [hcartan, d5Left_cartan]
  · intro i j
    rw [hcartan, d5Right_cartan]

/-- The same alpha7 parameter is central on both D5 over-Levi simple systems. -/
theorem e6_overLevi_values {A : Type*} [One A] (value : Fin 8 → A)
    (hvalue : ∀ i, i ≠ 6 → value i = 1) :
    (∀ i, value (d5Left i) = 1) ∧ (∀ i, value (d5Right i) = 1) := by
  constructor
  · intro i
    apply hvalue
    fin_cases i <;> decide
  · intro i
    apply hvalue
    fin_cases i <;> decide

/-- The same alpha6 parameter is central on the D5 over its original D4. -/
theorem d5_overLevi_values {A : Type*} [One A] (value : Fin 8 → A)
    (hvalue : ∀ i, i ≠ 5 → value i = 1) :
    ∀ i, value (d5Left i) = 1 := by
  intro i
  apply hvalue
  fin_cases i <;> decide

/-- The affine simple root has coefficient -3 or -4 at the marked node.
Its value is one by the SAME parameter order, not because that coefficient
vanishes. The root-coordinate equation is the standard highest-root input. -/
theorem affine_value_one {A : Type*} [Group A] (z affine : A) (m : ℕ)
    (hz : z ^ m = 1) (haffine : affine = z ^ (-(m : ℤ))) : affine = 1 := by
  rw [haffine, zpow_neg, zpow_natCast, hz, inv_one]

#check d4
#check d5Left
#check d5Right
#check d4_injective
#check d5Left_injective
#check d5Right_injective
#check d4_cartan
#check d5Left_cartan
#check d5Right_cartan
#check d5Left_nodes
#check d5Right_nodes
#check one_node_minimal
#check original_d5_pairings
#check e6_overLevi_values
#check d5_overLevi_values
#check affine_value_one
end Feit.E8InvertedOriginalOverLeviNodesR50
