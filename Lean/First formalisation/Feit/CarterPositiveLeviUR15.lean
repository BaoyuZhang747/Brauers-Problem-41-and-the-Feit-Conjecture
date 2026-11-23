import Feit.CarterInversionGeneratedR15
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! The positive root subgroup inside the original Levi splits the original U
with the original parabolic radical. Cardinalities follow from the actual
complement, without an assumed parabolic index or induced dimension. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.CarterPositiveLeviUR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G : Type*} [Group G]

theorem restrict_left_split {L U H : Subgroup G}
    (h : LeviSplit L U) (hHL : H ≤ L) : LeviSplit H U := by
  have hn : H ≤ Subgroup.normalizer U := hHL.trans
    (le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show U ≤ L ⊔ U from le_sup_right)).mp h.normal))
  refine ⟨Subgroup.normal_subgroupOf_sup_of_le_normalizer hn, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    calc H ⊓ U ≤ L ⊓ U := inf_le_inf_right U hHL
         _ = ⊥ := h.disjoint
  · intro x
    have hx : (x : G) ∈ (H : Set G) * (U : Set G) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right H U hn]
      exact x.property
    obtain ⟨l, hl, u, hu, he⟩ := hx
    exact ⟨⟨l, hl⟩, ⟨u, hu⟩, he.symm⟩

theorem split_card (L U : Subgroup G) (h : LeviSplit L U) :
    Nat.card L * Nat.card U = Nat.card ↥(L ⊔ U) := by
  have hc := (ParabolicLeviProjectionR13.complement (L ⊔ U) L U
    le_sup_left le_sup_right h.disjoint h.product).card_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show L ≤ L ⊔ U from le_sup_left)).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show U ≤ L ⊔ U from le_sup_right)).toEquiv] at hc
  exact hc

variable {I X Y : Type*} [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def positiveLeviU (J : Finset I) : Subgroup G :=
  C.generatedRoots {a | b.IsPos a ∧ a ∈ C.rootsIn J}

theorem positiveLeviU_le_levi (J : Finset I) : positiveLeviU C J ≤ C.levi J := by
  apply le_trans _ (show C.generatedRoots (C.rootsIn J) ≤ C.levi J from le_sup_right)
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  exact le_iSup_of_le a (le_iSup_of_le ha.2 le_rfl)

theorem positiveLeviU_sup_radical {p : ℕ} (hBN : SplitBNAxioms C p)
    (hproduct : ReducedWordProduct C) (J : Finset I) :
    positiveLeviU C J ⊔ C.radical b J = D.U := by
  rw [CarterInversionGeneratedR15.U_eq_generated_positive C hBN hproduct]
  apply le_antisymm
  · apply sup_le
    · apply iSup_le
      intro a
      apply iSup_le
      intro ha
      exact le_iSup_of_le a (le_iSup_of_le ha.1 le_rfl)
    · apply iSup_le
      intro a
      apply iSup_le
      intro ha
      exact le_iSup_of_le a (le_iSup_of_le ha.1 le_rfl)
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    by_cases h : a ∈ C.rootsIn J
    · have hh : C.rootGroup a ≤ positiveLeviU C J := by
        apply le_iSup_of_le a
        exact le_iSup_of_le (show a ∈ {a | b.IsPos a ∧ a ∈ C.rootsIn J}
          from ⟨ha, h⟩) le_rfl
      exact hh.trans le_sup_left
    · have hh : C.rootGroup a ≤ C.radical b J := by
        apply le_iSup_of_le a
        exact le_iSup_of_le (show a ∈ {a | b.IsPos a ∧ a ∉ C.rootsIn J}
          from ⟨ha, h⟩) le_rfl
      exact hh.trans le_sup_right

theorem positiveLeviU_card_mul_radical {p : ℕ} (hBN : SplitBNAxioms C p)
    (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    Nat.card (positiveLeviU C J) * Nat.card (C.radical b J) = Nat.card D.U := by
  have hh := split_card (positiveLeviU C J) (C.radical b J)
    (restrict_left_split (hgeo.full J hJ) (positiveLeviU_le_levi C J))
  rwa [positiveLeviU_sup_radical C hBN hproduct J] at hh

end Feit.CarterPositiveLeviUR15
