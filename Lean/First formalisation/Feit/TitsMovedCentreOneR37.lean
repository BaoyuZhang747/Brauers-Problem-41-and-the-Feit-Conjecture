import Feit.CyclicCentreSourceR12
import Mathlib.GroupTheory.Subgroup.Simple

/-! The moved Tits rows use the centre-one specialization of the retained
cyclic-centre construction. Faithfulness of the original character is not
needed: its restriction to the actual trivial centre is injective. -/
noncomputable section
namespace Feit.TitsMovedCentreOneR37

theorem exists_same_moved_realization
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (rho : OrdinaryIrreducibleCharacter G)
    (hnonabelian : ¬ IsMulCommutative G)
    (x : G) (m : ℕ) (horder : orderOf x = m)
    (hfield : rho.field ≤ cyclotomicField m) (hB : BrauerRealisationInput G) :
    ∃ D : CyclotomicMatchedPairRealization G rho (innerAutomorphisms G),
      D.ambient = G ∧ HEq D.lower (Subgroup.zpowers x) ∧
      D.pair.lowerDimension = 1 ∧ D.pair.alpha.degree = 1 ∧
      D.pair.alpha.field = cyclotomicField m := by
  have hcenter : Subgroup.center G = ⊥ := by
    rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact False.elim (hnonabelian (Subgroup.center_eq_top_iff.mp h))
  have hfaithful : Function.Injective rho.centralCharacter := by
    intro a b _
    apply Subtype.ext
    have ha : (a : G) = 1 := by
      exact Subgroup.mem_bot.mp (hcenter ▸ a.property)
    have hb : (b : G) = 1 := by
      exact Subgroup.mem_bot.mp (hcenter ▸ b.property)
    exact ha.trans hb.symm
  have hcard : Nat.card (Subgroup.center G) = 1 := by
    rw [hcenter]
    exact Nat.card_unique
  obtain ⟨D, ha, hl, hd, hdalpha, hf⟩ :=
    CyclicCentreSourceR12.exists_realization rho hfaithful hnonabelian x m horder hfield hB
  refine ⟨D, ha, ?_, hd, hdalpha, ?_⟩
  · simpa only [hcenter, FiniteCyclicCarrier.carrier, bot_sup_eq] using hl
  · simpa only [hcard, Nat.lcm_one_right] using hf

end Feit.TitsMovedCentreOneR37
