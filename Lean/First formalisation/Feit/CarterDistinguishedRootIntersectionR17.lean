import Feit.CarterSubsystemPositiveImagesR17

/-! Positive-root intersection for an actual distinguished Weyl element.
Both simple-image positivity conditions suffice to identify the original
root-span intersection; no cross-parabolic intersection theorem is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterDistinguishedRootIntersectionR17
open CarterSplitRootCarrierR14 CarterSubsystemPositiveImagesR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

private theorem inverse_simple_mem (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (w : D.W)
    (hw : ∀ i ∈ K, b.IsPos (C.act w i))
    (hinv : ∀ i ∈ J, b.IsPos (C.act w⁻¹ i))
    (a : I) (ha : a ∈ J) (hspan : C.act w⁻¹ a ∈ C.rootsIn K) :
    a ∈ C.imageSimple w K := by
  have hc : C.act w (C.act w⁻¹ a) = a := by simp [RootCoordinates.act]
  have hs : C.act w⁻¹ a ∈ b.support := by
    apply RootPositiveSpanSummandsR15.mem_support_of_indecomposable b _ (hinv a ha)
    intro i j hi hj heq
    have hparts := RootPositiveSpanSummandsR15.positive_summands_mem_span
      b K hK i j (C.act w⁻¹ a) hi hj heq hspan
    have hwi := positive_of_simple_images C K hK w hw i hi hparts.1
    have hwj := positive_of_simple_images C K hK w hw j hj hparts.2
    apply RootPositiveSpanSummandsR15.simple_indecomposable b a (hJ ha)
      (C.act w i) (C.act w j) hwi hwj
    have he := congrArg (fun x : X => (C.rootWeyl w) • x) heq
    simp only [smul_add, P.weylGroup_apply_root] at he
    change P.root (C.act w (C.act w⁻¹ a)) =
      P.root (C.act w i) + P.root (C.act w j) at he
    simpa only [hc] using he
  have haK := CarterPositiveSubsystemTransportR15.mem_simple_of_mem_span
    b K hK (C.act w⁻¹ a) hs hspan
  exact Finset.mem_map.mpr ⟨C.act w⁻¹ a, haK, hc⟩

theorem positive_root_intersection (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (w : D.W)
    (hw : ∀ i ∈ K, b.IsPos (C.act w i))
    (hinv : ∀ i ∈ J, b.IsPos (C.act w⁻¹ i))
    (a : I) (ha : b.IsPos a) (haJ : a ∈ C.rootsIn J) :
    C.act w⁻¹ a ∈ C.rootsIn K ↔ a ∈ C.rootsIn (J ∩ C.imageSimple w K) := by
  constructor
  · intro haK
    have aux : b.IsPos a ∧
        (a ∈ C.rootsIn J → C.act w⁻¹ a ∈ C.rootsIn K →
          a ∈ C.rootsIn (J ∩ C.imageSimple w K)) := by
      apply ha.induction_on_add
      · intro i hi
        refine ⟨b.isPos_of_mem_support hi, ?_⟩
        intro hiJ hiK
        have him := CarterPositiveSubsystemTransportR15.mem_simple_of_mem_span b J hJ i hi hiJ
        exact Submodule.subset_span ⟨i,
          Finset.mem_inter.mpr ⟨him, inverse_simple_mem C J K hJ hK w hw hinv i him hiK⟩, rfl⟩
      · intro i j k heq hi hj
        have hjpos : b.IsPos j := b.isPos_of_mem_support hj
        refine ⟨hi.1.add hjpos heq, ?_⟩
        intro hkJ hkK
        have hpartsJ := RootPositiveSpanSummandsR15.positive_summands_mem_span
          b J hJ i j k hi.1 hjpos heq hkJ
        have hiInv := positive_of_simple_images C J hJ w⁻¹ hinv i hi.1 hpartsJ.1
        have hjInv := positive_of_simple_images C J hJ w⁻¹ hinv j hjpos hpartsJ.2
        have he : P.root (C.act w⁻¹ k) =
            P.root (C.act w⁻¹ i) + P.root (C.act w⁻¹ j) := by
          have h := congrArg (fun x : X => (C.rootWeyl w⁻¹) • x) heq
          simpa only [RootCoordinates.act, smul_add, P.weylGroup_apply_root] using h
        have hpartsK := RootPositiveSpanSummandsR15.positive_summands_mem_span
          b K hK (C.act w⁻¹ i) (C.act w⁻¹ j) (C.act w⁻¹ k) hiInv hjInv he hkK
        have hjJ := CarterPositiveSubsystemTransportR15.mem_simple_of_mem_span
          b J hJ j hj hpartsJ.2
        have hjM : j ∈ C.rootsIn (J ∩ C.imageSimple w K) :=
          Submodule.subset_span ⟨j, Finset.mem_inter.mpr ⟨hjJ,
            inverse_simple_mem C J K hJ hK w hw hinv j hjJ hpartsK.2⟩, rfl⟩
        change P.root k ∈ C.rootSpan (J ∩ C.imageSimple w K)
        rw [heq]
        exact Submodule.add_mem _ (hi.2 hpartsJ.1 hpartsK.1) hjM
    exact aux.2 haJ haK
  · intro haM
    have hs : a ∈ C.rootsIn (C.imageSimple w K) := by
      change P.root a ∈ C.rootSpan (C.imageSimple w K)
      apply Submodule.span_mono (Set.image_mono
        (show ((J ∩ C.imageSimple w K : Finset I) : Set I) ⊆
          (C.imageSimple w K : Set I) from Finset.inter_subset_right))
      exact haM
    have hc : C.act w (C.act w⁻¹ a) = a := by simp [RootCoordinates.act]
    exact (CarterMovingRootSpanR14.rootsIn_act_iff C K w (C.act w⁻¹ a)).mp
      (hc.symm ▸ hs)

end Feit.CarterDistinguishedRootIntersectionR17
