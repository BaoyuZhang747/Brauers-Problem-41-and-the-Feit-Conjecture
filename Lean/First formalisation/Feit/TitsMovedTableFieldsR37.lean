import Feit.TitsMovedCentreOneR37
import Feit.DoubleCoverSmallQuadraticFieldsR36
import Feit.SmallUnitaryTwelfthFieldJoinR27
import Feit.DoubleCoverQuadraticPeriodR37

/-! The five literal fields of the ten moved Tits rows. The quadratic-period
identity is the already-used precise13 identity; every containment and lower
carrier is constructed natively on the same original character. -/
noncomputable section
namespace Feit.TitsMovedTableFieldsR37
open scoped BigOperators

theorem exists_from_five_literal_fields
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (rho : OrdinaryIrreducibleCharacter G) (hnonabelian : ¬ IsMulCommutative G)
    (h8 : ∃ x : G, orderOf x = 8) (h12 : ∃ x : G, orderOf x = 12)
    (h13 : ∃ x : G, orderOf x = 13)
    (hfields : (∃ a : ℂ, a ^ 2 = -2 ∧ rho.field = IntermediateField.adjoin ℚ {a}) ∨
      (∃ a : ℂ, a ^ 2 = 3 ∧ rho.field = IntermediateField.adjoin ℚ {a}) ∨
      (∃ a : ℂ, a ^ 2 = 2 ∧ rho.field = IntermediateField.adjoin ℚ {a}) ∨
      rho.field = ⊥ ∨
      (∃ a : ℂ, a ^ 2 = 13 ∧ rho.field = IntermediateField.adjoin ℚ {a}))
    (z : ℂ) (hz : z ^ 13 = 1)
    (hperiod : (2 * (∑ k ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), z ^ k) + 1) ^ 2 = 13)
    (hB : BrauerRealisationInput G) :
    ∃ (m : ℕ) (x : G), orderOf x = m ∧ (m = 8 ∨ m = 12 ∨ m = 1 ∨ m = 13) ∧
      ∃ D : CyclotomicMatchedPairRealization G rho (innerAutomorphisms G),
        D.ambient = G ∧ HEq D.lower (Subgroup.zpowers x) ∧
        D.pair.lowerDimension = 1 ∧ D.pair.alpha.degree = 1 ∧
        D.pair.alpha.field = cyclotomicField m := by
  have run (m : ℕ) (x : G) (hx : orderOf x = m)
      (hm : m = 8 ∨ m = 12 ∨ m = 1 ∨ m = 13) (hf : rho.field ≤ cyclotomicField m) :
      ∃ (m : ℕ) (x : G), orderOf x = m ∧ (m = 8 ∨ m = 12 ∨ m = 1 ∨ m = 13) ∧
        ∃ D : CyclotomicMatchedPairRealization G rho (innerAutomorphisms G),
          D.ambient = G ∧ HEq D.lower (Subgroup.zpowers x) ∧
          D.pair.lowerDimension = 1 ∧ D.pair.alpha.degree = 1 ∧
          D.pair.alpha.field = cyclotomicField m := by
    exact ⟨m, x, hx, hm, TitsMovedCentreOneR37.exists_same_moved_realization
      rho hnonabelian x m hx hf hB⟩
  rcases hfields with ⟨a, ha, hf⟩ | ⟨a, ha, hf⟩ | ⟨a, ha, hf⟩ | hf | ⟨a, ha, hf⟩
  · obtain ⟨x, hx⟩ := h8
    apply run 8 x hx (Or.inl rfl)
    rw [hf]
    exact DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight a ha
  · obtain ⟨x, hx⟩ := h12
    apply run 12 x hx (Or.inr (Or.inl rfl))
    rw [hf, ← SmallUnitaryTwelfthFieldJoinR27.three_sup_adjoin_of_sq_three a ha]
    exact le_sup_right
  · obtain ⟨x, hx⟩ := h8
    apply run 8 x hx (Or.inl rfl)
    rw [hf]
    exact DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight a ha
  · apply run 1 1 (orderOf_one) (Or.inr (Or.inr (Or.inl rfl)))
    rw [hf]
    exact bot_le
  · obtain ⟨x, hx⟩ := h13
    apply run 13 x hx (Or.inr (Or.inr (Or.inr rfl)))
    rw [hf]
    exact DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
      13 z hz {1, 3, 4, 9, 10, 12} a ha hperiod

end Feit.TitsMovedTableFieldsR37
