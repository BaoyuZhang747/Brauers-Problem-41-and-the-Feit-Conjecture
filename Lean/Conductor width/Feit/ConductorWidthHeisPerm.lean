import Feit.ConductorWidthHeisIndex
import Mathlib.GroupTheory.GroupAction.Quotient

/-! A permutation action detecting the prime Heisenberg center has at least
q squared points. In particular this holds for every faithful finite action. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg

variable (q : ℕ) [Fact q.Prime]

theorem action_card_ge_of_central_move {X : Type*} [Finite X] [MulAction (H q) X]
    (c : C q) (x : X) (hc : c.val • x ≠ x) : q ^ 2 ≤ Nat.card X := by
  have h := subgroup_index_ge_of_central_not_mem q (MulAction.stabilizer (H q) x) c hc
  rw [MulAction.index_stabilizer] at h
  rw [← Nat.card_coe_set_eq] at h
  exact h.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

def centralGenerator : C q := ⟨⟨0, 0, 1⟩, rfl, rfl⟩

theorem centralGenerator_ne_one : (centralGenerator q).val ≠ (1 : H q) := by
  intro h
  have hz := congrArg Heis.z h
  exact one_ne_zero hz

theorem faithful_action_card_ge {X : Type*} [Finite X] [MulAction (H q) X]
    [FaithfulSMul (H q) X] : q ^ 2 ≤ Nat.card X := by
  have hx : ∃ x : X, (centralGenerator q).val • x ≠ x := by
    by_contra! h
    apply centralGenerator_ne_one q
    apply eq_of_smul_eq_smul (α := X)
    intro x
    simpa using h x
  obtain ⟨x, hx⟩ := hx
  exact action_card_ge_of_central_move q (centralGenerator q) x hx

theorem permutation_degree_ge {X : Type*} [Finite X]
    (a : H q →* Equiv.Perm X) (ha : Function.Injective a) : q ^ 2 ≤ Nat.card X := by
  letI : MulAction (H q) X := MulAction.compHom X a
  letI : FaithfulSMul (H q) X := ⟨fun {g h} he => ha (Equiv.ext he)⟩
  exact faithful_action_card_ge q

end Feit.ConductorWidthUnitaryHeisenberg
