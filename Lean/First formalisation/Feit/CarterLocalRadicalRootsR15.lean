import Feit.CarterLocalRootNormalizationR15
import Feit.CarterPositiveLeviIntersectionR15

/-! The literal radical intersection inside an original Levi is generated
by its actual positive roots. The product decomposition is derived from
ordered commutators and the original full Levi split, not assumed. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.CarterLocalRadicalRootsR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLocalRootNormalizationR15 CarterPositiveLeviUR15
open CarterPositiveLeviIntersectionR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem localRootU_le_radical (M J : Finset I) :
    localRootU C M J ≤ C.radical b M := by
  refine iSup_le fun a => iSup_le fun ha => ?_
  exact le_iSup_of_le a (le_iSup_of_le ⟨ha.1, ha.2.2⟩ le_rfl)

theorem localRootU_le_levi (M J : Finset I) :
    localRootU C M J ≤ C.levi J := by
  apply le_trans _ (show C.generatedRoots (C.rootsIn J) ≤ C.levi J from le_sup_right)
  refine iSup_le fun a => iSup_le fun ha => ?_
  exact le_iSup_of_le a (le_iSup_of_le ha.2.1 le_rfl)

theorem positiveLeviU_sup_local (M J : Finset I) (hMJ : M ⊆ J) :
    positiveLeviU C M ⊔ localRootU C M J = positiveLeviU C J := by
  apply le_antisymm
  · apply sup_le
    · refine iSup_le fun a => iSup_le fun ha => ?_
      exact le_iSup_of_le a (le_iSup_of_le ⟨ha.1, rootsIn_mono C hMJ ha.2⟩ le_rfl)
    · refine iSup_le fun a => iSup_le fun ha => ?_
      exact le_iSup_of_le a (le_iSup_of_le ⟨ha.1, ha.2.1⟩ le_rfl)
  · refine iSup_le fun a => iSup_le fun ha => ?_
    by_cases hm : a ∈ C.rootsIn M
    · have hh : C.rootGroup a ≤ positiveLeviU C M := by
        apply le_iSup_of_le a
        exact le_iSup_of_le (show a ∈ {i | b.IsPos i ∧ i ∈ C.rootsIn M}
          from ⟨ha.1, hm⟩) le_rfl
      exact hh.trans le_sup_left
    · have hh : C.rootGroup a ≤ localRootU C M J := by
        apply le_iSup_of_le a
        exact le_iSup_of_le
          (show a ∈ {i | b.IsPos i ∧ i ∈ C.rootsIn J ∧ i ∉ C.rootsIn M}
            from ⟨ha.1, ha.2, hm⟩) le_rfl
      exact hh.trans le_sup_right

theorem localRootU_eq_radical_inf_levi {p : ℕ} (hBN : SplitBNAxioms C p)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hgeo : StandardLeviSplits C) (M J : Finset I)
    (hMJ : M ⊆ J) (hJ : J ⊆ b.support) :
    localRootU C M J = C.radical b M ⊓ C.levi J := by
  have hM : M ⊆ b.support := hMJ.trans hJ
  have hRU : C.radical b M ≤ D.U := by
    rw [← positiveLeviU_sup_radical C hBN hproduct M]
    exact le_sup_right
  have hn : positiveLeviU C M ≤ Subgroup.normalizer (localRootU C M J) :=
    generated_le_normalizer C hcomm M J hM hMJ
  apply le_antisymm (le_inf (localRootU_le_radical C M J) (localRootU_le_levi C M J))
  intro x hx
  have hxV : x ∈ positiveLeviU C J := by
    rw [positiveLeviU_eq_U_inf_levi C hBN hproduct hgeo J hJ]
    exact ⟨hRU hx.1, hx.2⟩
  have hxprod : x ∈ (positiveLeviU C M : Set G) * (localRootU C M J : Set G) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right
      (positiveLeviU C M) (localRootU C M J) hn]
    rw [positiveLeviU_sup_local C M J hMJ]
    exact hxV
  obtain ⟨v, hv, z, hz, he⟩ := hxprod
  change v * z = x at he
  have hvr : v ∈ C.radical b M := by
    have ht := (C.radical b M).mul_mem hx.1
      ((C.radical b M).inv_mem (localRootU_le_radical C M J hz))
    have hc : x * z⁻¹ = v := by
      rw [← he]
      exact mul_inv_cancel_right v z
    rwa [hc] at ht
  have hv1 : v = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← (hgeo.full M hM).disjoint]
    exact ⟨positiveLeviU_le_levi C M hv, hvr⟩
  rw [← he, hv1, one_mul]
  exact hz

end Feit.CarterLocalRadicalRootsR15
