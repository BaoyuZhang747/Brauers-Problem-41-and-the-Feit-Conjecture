import Feit.ConductorWidthCode
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Binary stabilizers and the orbit condition at the width threshold

These statements use an actual action of the additive binary vector space.
For a multiplicative elementary abelian subgroup U, the canonical action of
Additive U supplies this interface. No stabilizer or orbit-size conclusion is
assumed in constructing the point stabilizer.
-/

noncomputable section
namespace Feit.ConductorWidth.Code

variable {V : Type*} [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V]

theorem finrank_le_finsetInf_add_card {I : Type*} (s : Finset I)
    (H : I → Submodule F₂ V)
    (hH : ∀ i ∈ s, Module.finrank F₂ V ≤ Module.finrank F₂ (H i) + 1) :
    Module.finrank F₂ V ≤ Module.finrank F₂ ↥(s.inf H) + s.card := by
  classical
  revert hH
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.inf_empty]
    simp
  | @insert i s hi ih =>
    intro hH
    have hprevious := ih (fun j hj => hH j (Finset.mem_insert_of_mem hj))
    have hcurrent := hH i (Finset.mem_insert_self i s)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (H i) (s.inf H)
    have hsup := (H i ⊔ s.inf H).finrank_le
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hi]
    omega

theorem exists_common_nonzero {I : Type*} (s : Finset I)
    (H : I → Submodule F₂ V)
    (hH : ∀ i ∈ s, Module.finrank F₂ V ≤ Module.finrank F₂ (H i) + 1)
    (hsmall : s.card < Module.finrank F₂ V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, v ∈ H i := by
  have hdim := finrank_le_finsetInf_add_card s H hH
  have hpos : 0 < Module.finrank F₂ ↥(s.inf H) := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨v, fun hzero => hv (Subtype.ext hzero), ?_⟩
  have hmem : (v : V) ∈ ((s.inf H : Submodule F₂ V) : Set V) := v.property
  simpa only [Submodule.coe_finsetInf, Set.mem_iInter, SetLike.mem_coe] using hmem

section Action
variable {X : Type*} [AddAction V X]

def pointStabilizer (x : X) : Submodule F₂ V :=
  AddSubgroup.toZModSubmodule 2 (AddAction.stabilizer V x)

theorem mem_pointStabilizer (x : X) (v : V) :
    v ∈ pointStabilizer (V := V) x ↔ v +ᵥ x = x := Iff.rfl

theorem orbit_card_eq_pow_quotient (x : X) :
    Nat.card (AddAction.orbit V x) =
      2 ^ Module.finrank F₂ (V ⧸ pointStabilizer (V := V) x) := by
  have hmul := Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup V x)
  rw [Nat.card_prod] at hmul
  change Nat.card (AddAction.orbit V x) * Nat.card (pointStabilizer (V := V) x) = Nat.card V at hmul
  have hcardK : Nat.card ↥(pointStabilizer (V := V) x) =
      2 ^ Module.finrank F₂ (pointStabilizer (V := V) x) := by
    rw [Module.natCard_eq_pow_finrank (K := F₂)]
    simp [F₂, ZMod.card]
  have hcardV : Nat.card V = 2 ^ Module.finrank F₂ V := by
    rw [Module.natCard_eq_pow_finrank (K := F₂)]
    simp [F₂, ZMod.card]
  rw [hcardK, hcardV] at hmul
  apply Nat.mul_right_cancel (pow_pos (by decide : 0 < (2 : ℕ)) _)
  calc
    Nat.card (AddAction.orbit V x) * 2 ^ Module.finrank F₂ (pointStabilizer (V := V) x) =
        2 ^ Module.finrank F₂ V := hmul
    _ = 2 ^ Module.finrank F₂ (V ⧸ pointStabilizer (V := V) x) *
        2 ^ Module.finrank F₂ (pointStabilizer (V := V) x) := by
      rw [← pow_add, (pointStabilizer (V := V) x).finrank_quotient_add_finrank]

theorem orbit_card_le_two_iff (x : X) :
    Nat.card (AddAction.orbit V x) ≤ 2 ↔
      Module.finrank F₂ V ≤ Module.finrank F₂ (pointStabilizer (V := V) x) + 1 := by
  rw [orbit_card_eq_pow_quotient]
  have hp : 2 ^ Module.finrank F₂ (V ⧸ pointStabilizer (V := V) x) ≤ 2 ↔
      Module.finrank F₂ (V ⧸ pointStabilizer (V := V) x) ≤ 1 := by
    simpa using (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ)) :
      2 ^ Module.finrank F₂ (V ⧸ pointStabilizer (V := V) x) ≤ 2 ^ 1 ↔
        Module.finrank F₂ (V ⧸ pointStabilizer (V := V) x) ≤ 1)
  rw [hp]
  have hd := (pointStabilizer (V := V) x).finrank_quotient_add_finrank
  omega

theorem stabilizer_trace_count_lt_rank (x : X)
    (hlarge : 2 < Nat.card (AddAction.orbit V x)) :
    1 + Module.finrank F₂ (pointStabilizer (V := V) x) < Module.finrank F₂ V := by
  have hnot : ¬ Module.finrank F₂ V ≤ Module.finrank F₂ (pointStabilizer (V := V) x) + 1 := by
    intro h
    have := (orbit_card_le_two_iff x).mpr h
    omega
  omega

theorem exists_nonzero_fixing_tuple {n : ℕ} (x : Fin n → X)
    (hn : n < Module.finrank F₂ V)
    (hx : ∀ i, Nat.card (AddAction.orbit V (x i)) ≤ 2) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, v +ᵥ x i = x i := by
  classical
  obtain ⟨v, hv, hfix⟩ := exists_common_nonzero (Finset.univ : Finset (Fin n))
    (fun i => pointStabilizer (V := V) (x i))
    (fun i _ => (orbit_card_le_two_iff (x i)).mp (hx i)) (by simpa using hn)
  exact ⟨v, hv, fun i => (mem_pointStabilizer (V := V) (x i) v).mp (hfix i (Finset.mem_univ i))⟩

end Action
end Feit.ConductorWidth.Code
