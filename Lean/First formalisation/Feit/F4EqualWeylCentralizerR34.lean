import Feit.F4EqualOriginalPeriodR34
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The two order-three Weyl centralizers used for the original norm-three
coefficient calculation. Only the actual A2 Weyl-group identification is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualWeylCentralizerR34

private theorem commuting_three_permutations :
    ∀ c g : Equiv.Perm (Fin 3), c ^ 3 = 1 → c ≠ 1 → g * c = c * g →
      g = 1 ∨ g = c ∨ g = c ^ 2 := by
  decide +kernel

theorem perm_three_centralizer_card (c : Equiv.Perm (Fin 3))
    (hc : orderOf c = 3) : Nat.card (Subgroup.centralizer ({c} : Set _)) = 3 := by
  have hpow : c ^ 3 = 1 := by simpa only [hc] using pow_orderOf_eq_one c
  have hne : c ≠ 1 := by
    intro h
    have h1 : orderOf c = 1 := by rw [h, orderOf_one]
    omega
  have heq : Subgroup.centralizer ({c} : Set _) = Subgroup.zpowers c := by
    apply le_antisymm
    · intro g hg
      rcases commuting_three_permutations c g hpow hne
        (Subgroup.mem_centralizer_singleton_iff.mp hg) with h1 | h2 | h3
      · rw [h1]
        exact (Subgroup.zpowers c).one_mem
      · rw [h2]
        exact Subgroup.mem_zpowers c
      · rw [h3]
        exact Subgroup.npow_mem_zpowers c 2
    · exact Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  rw [heq, Nat.card_zpowers, hc]

/-- Transport through the cited identification of the actual A2 Weyl group. -/
theorem actual_a2_centralizer_card {W : Type*} [Group W]
    (e : W ≃* Equiv.Perm (Fin 3)) (c : W) (hc : orderOf c = 3) :
    Nat.card (Subgroup.centralizer ({c} : Set W)) = 3 := by
  let ce : Subgroup.centralizer ({c} : Set W) ≃
      Subgroup.centralizer ({e c} : Set (Equiv.Perm (Fin 3))) :=
    Equiv.subtypeEquiv e.toEquiv fun g => by
      rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
      constructor
      · intro h
        change e g * e c = e c * e g
        simpa only [map_mul] using congrArg e h
      · intro h
        change e g * e c = e c * e g at h
        apply e.injective
        simpa only [map_mul] using h
  exact (Nat.card_congr ce).trans
    (perm_three_centralizer_card (e c) ((e.orderOf_eq c).trans hc))

/-- Both original factors have the Weyl centralizer of cardinality three. -/
theorem original_pair_centralizer_cards {W : Type*} [Group W]
    (e : W ≃* Equiv.Perm (Fin 3)) (c : W) (hc : orderOf c = 3)
    (f : ℕ) (hf : 0 < f) :
    Nat.card (Subgroup.centralizer ({c ^ F4EqualOriginalPeriodR34.cofactor f} : Set W)) = 3 ∧
      Nat.card (Subgroup.centralizer
        ({(c⁻¹) ^ F4EqualOriginalPeriodR34.cofactor f} : Set W)) = 3 := by
  obtain ⟨hp, hm⟩ := F4EqualOriginalPeriodR34.weyl_cofactor_order c hc f hf
  exact ⟨actual_a2_centralizer_card e _ hp, actual_a2_centralizer_card e _ hm⟩

end Feit.F4EqualWeylCentralizerR34
