import Feit.ConductorWidthHeisPerm
import Feit.NormalizedMackeyRestriction
import Mathlib.GroupTheory.Subgroup.Simple

/-! A normally generating Heisenberg central root excludes low-index proper
subgroups. This gives the required primitivity implication without the exact
minimum-permutation-degree classification. Normal generation remains explicit. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg

variable (q : ℕ) [Fact q.Prime] {G : Type*} [Group G] [Finite G]

theorem subgroup_index_ge_of_normal_generation
    (j : H q →* G) (c : C q)
    (hgen : Subgroup.normalClosure ({j c.val} : Set G) = ⊤)
    (K : Subgroup G) (hK : K ≠ ⊤) : q ^ 2 ≤ K.index := by
  have hcore : j c.val ∉ K.normalCore := by
    intro hc
    have hle : Subgroup.normalClosure ({j c.val} : Set G) ≤ K.normalCore :=
      Subgroup.normalClosure_le_normal (by simpa using hc)
    rw [hgen] at hle
    exact hK (top_unique (hle.trans K.normalCore_le))
  let a : G →* Equiv.Perm (G ⧸ K) := MulAction.toPermHom G (G ⧸ K)
  have ha : a (j c.val) ≠ 1 := by
    intro h
    apply hcore
    rw [K.normalCore_eq_ker]
    exact h
  have hx : ∃ x : G ⧸ K, a (j c.val) x ≠ x := by
    by_contra! hx
    apply ha
    exact Equiv.ext hx
  obtain ⟨x, hx⟩ := hx
  letI : MulAction (H q) (G ⧸ K) := MulAction.compHom (G ⧸ K) j
  exact action_card_ge_of_central_move q c x hx

theorem subgroup_index_ge_of_simple [IsSimpleGroup G]
    (j : H q →* G) (hj : Function.Injective j)
    (K : Subgroup G) (hK : K ≠ ⊤) : q ^ 2 ≤ K.index := by
  apply subgroup_index_ge_of_normal_generation q j (centralGenerator q) ?_ K hK
  apply Subgroup.normalClosure_normal.eq_bot_or_eq_top.resolve_left
  have hn : j (centralGenerator q).val ≠ 1 := by
    intro h
    exact centralGenerator_ne_one q (hj (h.trans (map_one j).symm))
  simpa using hn

theorem primitive_of_degree_lt_sq_and_normal_generation
    (j : H q →* G) (c : C q)
    (hgen : Subgroup.normalClosure ({j c.val} : Set G) = ⊤)
    (χ : Feit.OrdinaryIrreducibleCharacter G) (hd : χ.degree < q ^ 2) :
    χ.IsPrimitive := by
  rintro ⟨K, hK, β, he⟩
  have hv := congrFun he 1
  rw [χ.character_one, Feit.NormalizedMackeyRestriction.induced_degree] at hv
  have heq : χ.degree = K.index * β.degree := by exact_mod_cast hv
  have hβ := β.degree_pos
  have hi := subgroup_index_ge_of_normal_generation q j c hgen K hK
  have hm : K.index ≤ K.index * β.degree := by nlinarith
  omega

end Feit.ConductorWidthUnitaryHeisenberg
