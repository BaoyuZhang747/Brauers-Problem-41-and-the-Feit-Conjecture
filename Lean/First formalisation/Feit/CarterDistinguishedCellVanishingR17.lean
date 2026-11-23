import Feit.CarterCuspidalKernelR17
import Feit.CarterDistinguishedRootIntersectionR17
import Feit.CarterOriginalUnstableCellR17

/-! Actual distinguished cells outside the original cuspidal-pair stabilizer
vanish. A proper simple intersection and all radical root conditions are
derived; no cross-parabolic intersection or component-vanishing premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterDistinguishedCellVanishingR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterSubsystemPositiveImagesR17 CarterDistinguishedRootIntersectionR17
open CoinducedSupportEvaluationR16 CoinducedDoubleCosetDecompositionR16
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem intersection_proper (J : Finset I) (w : D.W)
    (hnot : C.imageSimple w J ≠ J) : J ∩ C.imageSimple w J ⊂ J := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.inter_subset_left, ?_⟩
  intro he
  have hsub : J ⊆ C.imageSimple w J := by
    intro a ha
    have hi : a ∈ J ∩ C.imageSimple w J := he.symm ▸ ha
    exact (Finset.mem_inter.mp hi).2
  apply hnot
  exact (Finset.eq_of_subset_of_card_le hsub
    (by simp only [RootCoordinates.imageSimple, Finset.card_map, le_refl])).symm

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C) {d : ℕ}
  (J : Finset I) (hJ : J ⊆ b.support)
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (hcusp : Cuspidal C J ρ)
  (w : D.W) (hw : ∀ a ∈ J, b.IsPos (C.act w a))
  (hinv : ∀ a ∈ J, b.IsPos (C.act w⁻¹ a))

include hBN hproduct hcomm hroot hcusp hw hinv in
theorem component_eq_zero_of_not_stable (hnot : C.imageSimple w J ≠ J) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∀ A : Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ))
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)),
      component (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)
        (cellOf (C.parabolic b J) (C.representative w)) A = 0 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  intro A
  have hM := intersection_proper C J w hnot
  have hroots : ∀ a : I, b.IsPos a → a ∈ C.rootsIn J →
      a ∉ C.rootsIn (J ∩ C.imageSimple w J) →
      b.IsPos (C.act w⁻¹ a) ∧ C.act w⁻¹ a ∉ C.rootsIn J := by
    intro a ha haJ haM
    exact ⟨positive_of_simple_images C J hJ w⁻¹ hinv a ha haJ,
      fun h => haM ((positive_root_intersection C J J hJ hJ w hw hinv a ha haJ).mp h)⟩
  apply hom_ext_of_doubleCoset (C.parabolic b J) _ (C.representative w) _ 0
  · intro v x hx
    exact component_support _ _ (C.representative w) A x v hx
  · intro v x hx
    rfl
  · change kernel _ _ _ (C.representative w) = 0
    exact CarterCuspidalKernelR17.kernel_eq_zero_of_root_images C hBN hproduct hcomm
      hroot hgeo J hJ ρ hcusp (J ∩ C.imageSimple w J) hM w hroots _

include hBN hproduct hcomm hroot hcusp hw hinv in
theorem component_eq_zero_of_not_pair [Representation.IsIrreducible ρ]
    (hnot : ¬ pairStabilizes C J ρ w) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∀ A : Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ))
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)),
      component (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)
        (cellOf (C.parabolic b J) (C.representative w)) A = 0 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  intro A
  by_cases hs : C.imageSimple w J = J
  · exact CarterOriginalUnstableCellR17.component_eq_zero_of_not_pair C J ρ w hs hnot
      hBN hroot hgeo hJ A
  · exact component_eq_zero_of_not_stable C hBN hproduct hcomm hroot hgeo
      J hJ ρ hcusp w hw hinv hs A

end Feit.CarterDistinguishedCellVanishingR17
