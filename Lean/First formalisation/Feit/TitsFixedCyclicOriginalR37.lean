import Feit.TitsFieldFixedPairR37
import Feit.TitsCyclicOutsideLinesR37
import Feit.DoubleCoverSmallQuadraticFieldsR36

/-! The rational and cubic fixed Tits rows on actual outsiders of orders4
and12. The nonsplit ambient group is retained throughout. -/
noncomputable section
namespace Feit.TitsFixedCyclicOriginalR37
open FiniteCyclicCarrier

private theorem exists_from_odd_value
    {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
    (hindex : T.index = 2) (hnonabelian : ¬ IsMulCommutative T)
    (hC : Subgroup.centralizer (T : Set E) = ⊥)
    (rho : OrdinaryIrreducibleCharacter T) (X : OrdinaryIrreducibleCharacter E)
    (hX : ∀ t : T, X.character t.val = rho.character t)
    (h : E) (hout : h ∉ T) (m : ℕ) (hm : 0 < m)
    (c : ℂˣ) (hc : IsPrimitiveRoot (c : ℂ) m)
    (hdiv : m ∣ orderOf h) (hodd : Nat.Coprime 2 m)
    (hfield : X.field ≤ cyclotomicField m) (hB : BrauerRealisationInput E) :
    ∃ Y : carrier (⊥ : Subgroup E) h →* ℂˣ,
      ∃ P : CyclotomicMatchedPairData T (carrier (⊥ : Subgroup E) h) rho (conjugationImage T),
        P.alpha.field = cyclotomicField m ∧ P.lowerDimension = 1 ∧
        characterField (fun y => (Y y : ℂ)) = cyclotomicField m ∧
        (∀ g : E, (P.upper.character g : ℂ) = X.character g) ∧
        (∀ y, (P.lower.character y : ℂ) = (Y y : ℂ)) := by
  obtain ⟨Y, _, hYfield, halpha, hcover, _, hproper⟩ :=
    TitsCyclicOutsideLinesR37.exists_line_on_actual_outsider
      T hindex h hout hnonabelian m hm c hc hdiv hodd
  have hY (x : (T ⊓ carrier (⊥ : Subgroup E) h : Subgroup E)) :
      (Y ⟨x.val, x.property.2⟩ : ℂ) = (alpha T ⊥ h Y).character x :=
    (OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _).symm
  obtain ⟨P, hPa, hd, hu, hl⟩ := TitsFieldFixedPairR37.exists_same_pair
    T (carrier ⊥ h) rho X hX Y (alpha T ⊥ h Y) hY hC hcover hproper
      (hfield.trans_eq halpha.symm) (by rw [hYfield, halpha]) hB
  exact ⟨Y, P, by rw [hPa]; exact halpha, hd, hYfield, hu, hl⟩

theorem exists_from_rational_or_cubic_table_field
    {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
    (hindex : T.index = 2) (hnonabelian : ¬ IsMulCommutative T)
    (hC : Subgroup.centralizer (T : Set E) = ⊥)
    (rho : OrdinaryIrreducibleCharacter T) (X : OrdinaryIrreducibleCharacter E)
    (hX : ∀ t : T, X.character t.val = rho.character t)
    (h4 : ∃ h : E, h ∉ T ∧ orderOf h = 4)
    (h12 : ∃ h : E, h ∉ T ∧ orderOf h = 12)
    (hfields : X.field = ⊥ ∨
      ∃ a : ℂ, a ^ 2 = -3 ∧ X.field = IntermediateField.adjoin ℚ {a})
    (hB : BrauerRealisationInput E) :
    ∃ (H : Subgroup E) (Y : H →* ℂˣ),
      ∃ P : CyclotomicMatchedPairData T H rho (conjugationImage T),
        (P.alpha.field = cyclotomicField 1 ∨ P.alpha.field = cyclotomicField 3) ∧
        P.lowerDimension = 1 ∧
        characterField (fun y => (Y y : ℂ)) = P.alpha.field ∧
        (∀ g : E, (P.upper.character g : ℂ) = X.character g) ∧
        (∀ y, (P.lower.character y : ℂ) = (Y y : ℂ)) := by
  rcases hfields with hrational | ⟨a, ha, hfield⟩
  · obtain ⟨h, hout, horder⟩ := h4
    obtain ⟨Y, P, hp, hd, hy, hu, hl⟩ := exists_from_odd_value T hindex hnonabelian
      hC rho X hX h hout 1 (by decide) 1 IsPrimitiveRoot.one
      (by rw [horder]; decide) (by decide) (by rw [hrational]; exact bot_le) hB
    exact ⟨carrier ⊥ h, Y, P, Or.inl hp, hd, hy.trans hp.symm, hu, hl⟩
  · obtain ⟨h, hout, horder⟩ := h12
    let c : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)
    have hc : IsPrimitiveRoot (c : ℂ) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hf : X.field ≤ cyclotomicField 3 := by
      rw [hfield]
      exact DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three a ha
    obtain ⟨Y, P, hp, hd, hy, hu, hl⟩ := exists_from_odd_value T hindex hnonabelian
      hC rho X hX h hout 3 (by decide) c hc
      (by rw [horder]; decide) (by decide) hf hB
    exact ⟨carrier ⊥ h, Y, P, Or.inr hp, hd, hy.trans hp.symm, hu, hl⟩

end Feit.TitsFixedCyclicOriginalR37
