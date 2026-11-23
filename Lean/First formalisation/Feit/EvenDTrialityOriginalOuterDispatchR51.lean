import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! The actual finite outer-group dispatch in the original D4 proof.
The graph factor is the literal permutation group of the three outer
nodes. A subgroup whose graph projection has more than two elements and
whose pure graph intersection is nontrivial must contain the pure C3.
No direct-product splitting of the full character stabilizer is assumed.
-/

set_option Elab.async false
namespace Feit.EvenDTrialityOriginalOuterDispatchR51

abbrev Graph := Equiv.Perm (Fin 3)
def triality : Graph := Equiv.swap 0 1 * Equiv.swap 1 2

theorem triality_on_labels (i : Fin 3) : triality i = ![1,2,0] i := by
  revert i
  decide

theorem graph_cases (k : Graph) :
    k = 1 ∨ k = Equiv.swap 0 1 ∨ k = Equiv.swap 0 2 ∨
      k = Equiv.swap 1 2 ∨ k = triality ∨ k = triality ^ 2 := by
  revert k
  decide

theorem nonidentity_graph_cases : ∀ k : Graph, k ≠ 1 →
    k = triality ∨ k ^ 2 = triality ∨
      ((∀ h : Graph, h * k = k * h → h = 1 ∨ h = k) ∧
        ∀ h : Graph, h * k ≠ k * h →
          h * k * h⁻¹ * k⁻¹ = triality ∨ (h * k * h⁻¹ * k⁻¹) ^ 2 = triality) := by
  intro k hk
  rcases graph_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (hk rfl).elim
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | apply Or.inr
      apply Or.inr
      constructor <;> intro h <;>
        rcases graph_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem point_stabilizer_card (i : Fin 3) :
    Fintype.card {g : Graph // g i = i} = 2 := by
  revert i
  decide

theorem graph_subgroup_fixing_class (H : Subgroup Graph) (i : Fin 3)
    (hfix : ∀ g ∈ H, g i = i) : Nat.card H ≤ 2 := by
  classical
  let f : H → {g : Graph // g i = i} := fun g => ⟨g, hfix g g.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {g : Graph // g i = i} => z.val) h
  have hc := Fintype.card_le_of_injective f hf
  rw [point_stabilizer_card] at hc
  simpa only [Nat.card_eq_fintype_card] using hc

theorem original_pure_triality
    {F : Type*} [Group F] (A : Subgroup (F × Graph))
    (hlarge : 2 < Nat.card (A.map (MonoidHom.snd F Graph)))
    (hnontrivial : ∃ k : Graph, k ≠ 1 ∧ (1,k) ∈ A) :
    (1,triality) ∈ A := by
  classical
  obtain ⟨k,hk,hkA⟩ := hnontrivial
  rcases nonidentity_graph_cases k hk with h | h | ⟨hcentral,hcomm⟩
  · simpa only [h] using hkA
  · have hp := A.pow_mem hkA 2
    simpa only [Prod.pow_def,one_pow,h] using hp
  · let H := A.map (MonoidHom.snd F Graph)
    have hn : ∃ h ∈ H, h*k ≠ k*h := by
      by_contra he
      have hall : ∀ h ∈ H, h*k=k*h := by simpa only [not_exists,not_and,not_not] using he
      let f : H → {h : Graph // h=1 ∨ h=k} :=
        fun h => ⟨h,hcentral h (hall h h.property)⟩
      have hf : Function.Injective f := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : {g : Graph // g=1 ∨ g=k} => z.val) h
      have hc := Fintype.card_le_of_injective f hf
      have hcard : Fintype.card {g : Graph // g=1 ∨ g=k} = 2 := by
        rw [Fintype.card_of_subtype ({1,k} : Finset Graph) (by intro g; simp)]
        simp [hk.symm]
      rw [hcard] at hc
      have hc' : Nat.card H ≤ 2 := by simpa only [Nat.card_eq_fintype_card] using hc
      exact (not_le_of_gt hlarge) hc'
    obtain ⟨h,hh,hne⟩ := hn
    obtain ⟨x,hx,hxh⟩ := hh
    change x.2=h at hxh
    have hc : (1,h*k*h⁻¹*k⁻¹) ∈ A := by
      have hm := A.mul_mem (A.mul_mem (A.mul_mem hx hkA) (A.inv_mem hx)) (A.inv_mem hkA)
      simpa only [Prod.mul_def,Prod.fst_inv,Prod.snd_inv,mul_one,one_mul,inv_one,mul_inv_cancel,hxh] using hm
    rcases hcomm h hne with he | he
    · simpa only [he] using hc
    · have hp := A.pow_mem hc 2
      simpa only [Prod.pow_def,one_pow,he] using hp

theorem original_pure_C3
    {F : Type*} [Group F] (A : Subgroup (F × Graph))
    (hlarge : 2 < Nat.card (A.map (MonoidHom.snd F Graph)))
    (hnontrivial : ∃ k : Graph, k ≠ 1 ∧ (1,k) ∈ A) :
    ∀ k ∈ Subgroup.zpowers triality, (1,k) ∈ A := by
  intro k hk
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  have h := A.zpow_mem (original_pure_triality A hlarge hnontrivial) n
  simpa only [Prod.pow_def,one_zpow] using h

end Feit.EvenDTrialityOriginalOuterDispatchR51
