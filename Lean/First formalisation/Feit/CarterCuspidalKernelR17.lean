import Feit.CoinducedKernelFixedVectorsR16
import Feit.CarterLocalRadicalRootsR15
import Feit.CarterMovingRootGroupsR15
import Feit.ParabolicLeviProjectionR13

/-! Actual local radical generators place the kernel in the original
cuspidal fixed space. Root-sign and root-span conditions are intermediate
inputs here; a distinguished representative supplies them separately. -/
noncomputable section
namespace Feit.CarterCuspidalKernelR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLocalRootNormalizationR15 CarterLocalRadicalRootsR15
open CarterMovingRootGroupsR15 CoinducedSupportEvaluationR16
open CoinducedKernelFixedVectorsR16 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)

include hBN hproduct hcomm hroot hgeo in
theorem local_radical_le_conjugate (M J : Finset I) (hMJ : M ⊆ J)
    (hJ : J ⊆ b.support) (w : D.W)
    (hroots : ∀ a : I, b.IsPos a → a ∈ C.rootsIn J → a ∉ C.rootsIn M →
      b.IsPos (C.act w⁻¹ a) ∧ C.act w⁻¹ a ∉ C.rootsIn J) :
    C.radical b M ⊓ C.levi J ≤
      C.conjugate (C.representative w) (C.radical b J) := by
  rw [← localRootU_eq_radical_inf_levi C hBN hproduct hcomm hgeo M J hMJ hJ]
  refine iSup_le fun a => iSup_le fun ha => ?_
  have ht := hroots a ha.1 ha.2.1 ha.2.2
  have hr : C.rootGroup (C.act w⁻¹ a) ≤ C.radical b J :=
    le_iSup_of_le (C.act w⁻¹ a) (le_iSup_of_le ht le_rfl)
  have he : C.rootGroup a =
      C.conjugate (C.representative w) (C.rootGroup (C.act w⁻¹ a)) := by
    rw [rootGroup_conjugate C hBN hroot]
    congr 1
    simp [RootCoordinates.act]
  rw [he]
  exact Subgroup.map_mono hr

include hBN hproduct hcomm hroot in
theorem kernel_eq_zero_of_root_images {d : ℕ}
    (J : Finset I) (hJ : J ⊆ b.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (hcusp : Cuspidal C J ρ)
    (M : Finset I) (hMJ : M ⊂ J) (w : D.W)
    (hroots : ∀ a : I, b.IsPos a → a ∈ C.rootsIn J → a ∉ C.rootsIn M →
      b.IsPos (C.act w⁻¹ a) ∧ C.act w⁻¹ a ∉ C.rootsIn J) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∀ A : Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ))
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)),
      kernel (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)
        A (C.representative w) = 0 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  intro A
  apply LinearMap.ext
  intro v
  change kernel _ _ A (C.representative w) v = 0
  apply hcusp M hMJ
  intro h
  have hz := local_radical_le_conjugate C hBN hproduct hcomm hroot hgeo
    M J hMJ.subset hJ w hroots
    (show ((h : C.levi J) : G) ∈ C.radical b M ⊓ C.levi J from
      ⟨h.property, (h : C.levi J).property⟩)
  obtain ⟨u, hu, he⟩ := hz
  change C.representative w * u * (C.representative w)⁻¹ = ((h : C.levi J) : G) at he
  have hrel : ((h : C.levi J) : G) * C.representative w = C.representative w * u := by
    rw [← he]
    group
  have hv := kernel_fixed_of_relation (C.parabolic b J)
    (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)
    A (C.representative w) (Subgroup.inclusion le_sup_left (h : C.levi J))
    (Subgroup.inclusion le_sup_right (⟨u, hu⟩ : C.radical b J)) hrel
    (inflate_radical _ _ _ _ _ _ _ ρ ⟨u, hu⟩) v
  have hl := inflate_levi (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ
    (h : C.levi J)
  have heval := LinearMap.congr_fun hl (kernel _ _ A (C.representative w) v)
  exact heval.symm.trans hv

end Feit.CarterCuspidalKernelR17
