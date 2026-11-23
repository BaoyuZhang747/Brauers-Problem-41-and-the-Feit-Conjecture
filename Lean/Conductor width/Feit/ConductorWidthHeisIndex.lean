import Feit.ConductorWidthUnitaryHGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! Elementary proper-index obstruction inside the actual prime Heisenberg
group. A subgroup disjoint from its center has at most q elements. -/

noncomputable section
open scoped Classical commutatorElement
namespace Feit.ConductorWidthUnitaryHeisenberg

variable (q : ℕ) [Fact q.Prime]

theorem subgroup_card_le_of_inf_central_eq_bot (K : Subgroup (H q))
    (hK : K ⊓ C q = ⊥) : Nat.card K ≤ q := by
  have hcentral (u : H q) (hu : u ∈ K) (hc : u ∈ C q) : u = 1 := by
    have hm : u ∈ K ⊓ C q := ⟨hu, hc⟩
    rw [hK] at hm
    exact Subgroup.mem_bot.mp hm
  have heq (a b : K) (hx : a.val.x = b.val.x) (hy : a.val.y = b.val.y) : a = b := by
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply hcentral (a.val⁻¹ * b.val) (K.mul_mem (K.inv_mem a.property) b.property)
    change (-a.val.x + b.val.x = 0) ∧ (-a.val.y + b.val.y = 0)
    simp [hx, hy]
  have hdet (a b : K) : a.val.x * b.val.y - b.val.x * a.val.y = 0 := by
    have hm : ⁅a.val, b.val⁆ ∈ K := by
      rw [commutatorElement_def]
      exact K.mul_mem (K.mul_mem (K.mul_mem a.property b.property)
        (K.inv_mem a.property)) (K.inv_mem b.property)
    have hc := hcentral _ hm (commutator_mem a.val b.val)
    have hz := congrArg Heis.z hc
    simpa [commutator_formula] using hz
  by_cases hx : ∃ a : K, a.val.x ≠ 0
  · obtain ⟨a, ha⟩ := hx
    have hinj : Function.Injective (fun b : K => b.val.x) := by
      intro b c hbc
      change b.val.x = c.val.x at hbc
      apply heq b c hbc
      apply mul_left_cancel₀ ha
      have hb := sub_eq_zero.mp (hdet a b)
      have hc := sub_eq_zero.mp (hdet a c)
      rw [hb, hc, hbc]
    simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective _ hinj
  · push_neg at hx
    have hinj : Function.Injective (fun b : K => b.val.y) := by
      intro b c hbc
      exact heq b c ((hx b).trans (hx c).symm) hbc
    simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective _ hinj

theorem subgroup_index_ge_of_inf_central_eq_bot (K : Subgroup (H q))
    (hK : K ⊓ C q = ⊥) : q ^ 2 ≤ K.index := by
  have hc := subgroup_card_le_of_inf_central_eq_bot q K hK
  have he := K.card_mul_index
  rw [card_H] at he
  have hp : 0 < q := (Fact.out : q.Prime).pos
  have hm := Nat.mul_le_mul_right K.index hc
  nlinarith

theorem inf_central_eq_bot_of_central_not_mem (K : Subgroup (H q))
    (c : C q) (hc : c.val ∉ K) : K ⊓ C q = ⊥ := by
  let L : Subgroup (C q) := K.comap (C q).subtype
  letI : Fact (Nat.card (C q)).Prime := ⟨by rw [card_C]; exact Fact.out⟩
  rcases L.eq_bot_or_eq_top_of_prime_card with hL | hL
  · apply le_antisymm ?_ bot_le
    intro u hu
    have hm : (⟨u, hu.2⟩ : C q) ∈ L := hu.1
    rw [hL, Subgroup.mem_bot] at hm
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)
  · exact (hc (show c ∈ L by rw [hL]; exact Subgroup.mem_top c)).elim

theorem subgroup_index_ge_of_central_not_mem (K : Subgroup (H q))
    (c : C q) (hc : c.val ∉ K) : q ^ 2 ≤ K.index :=
  subgroup_index_ge_of_inf_central_eq_bot q K
    (inf_central_eq_bot_of_central_not_mem q K c hc)

end Feit.ConductorWidthUnitaryHeisenberg
