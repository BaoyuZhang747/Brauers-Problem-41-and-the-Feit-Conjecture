import Feit.RootPositiveSpanSummandsR15
import Feit.CarterLongestUniquenessR15
import Feit.CarterTransportedBaseR15

/-! Actual subsystem longest elements send simple roots to negative simples.
Consequently a relative wall sends the smaller simple set into the original
base. Neither simple-image behavior nor a gallery is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLongestSimpleImageR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeWallSignR15 CarterLongestUniquenessR15
open CarterGalleryRootCertificatesR14 RootPositiveSpanSummandsR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem longest_negative_simple (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ J) :
    P.reflectionPerm (C.act (longest.value J) a) (C.act (longest.value J) a) ∈ J := by
  let w := longest.value J
  let beta := P.reflectionPerm (C.act w a) (C.act w a)
  have hw := longest.in_subgroup J hJ
  have hspan : C.act w a ∈ C.rootsIn J :=
    ((closure_preserves C J hJ w hw).1 J (fun _ h => h) a).mpr
      (mem_rootsIn_of_mem C J ha)
  have hbetaRoot : P.root beta = -P.root (C.act w a) := by
    simp only [beta, P.root_reflectionPerm, P.reflection_apply_self]
  have hbetaSpan : beta ∈ C.rootsIn J := by
    change P.root beta ∈ C.rootSpan J
    rw [hbetaRoot]
    exact (C.rootSpan J).neg_mem hspan
  have hbetaPos : b.IsPos beta :=
    (reflected_self_pos_iff P b (C.act w a)).mpr
      (longest.reverses J hJ a (mem_rootsIn_of_mem C J ha)
        (b.isPos_of_mem_support (hJ ha)))
  have hbetaSimple : beta ∈ b.support := by
    apply mem_support_of_indecomposable b beta hbetaPos
    intro i j hi hj heq
    have hs := positive_summands_mem_span b J hJ i j beta hi hj heq hbetaSpan
    have hnI := inverse_reverses C J hJ w hw (longest.reverses J hJ) i hs.1 hi
    have hnJ := inverse_reverses C J hJ w hw (longest.reverses J hJ) j hs.2 hj
    have hpI := (reflected_self_pos_iff P b (C.act w⁻¹ i)).mpr hnI
    have hpJ := (reflected_self_pos_iff P b (C.act w⁻¹ j)).mpr hnJ
    let L := RootPairing.Equiv.weightEquiv P P (C.rootWeyl w⁻¹).val
    have hmap (z : I) : L (P.root z) = P.root (C.act w⁻¹ z) :=
      CarterTransportedBaseR15.weight_root (C.rootWeyl w⁻¹).val z
    have hcancel : C.act w⁻¹ (C.act w a) = a := by
      simp [RootCoordinates.act]
    have hadd : P.root a =
        P.root (P.reflectionPerm (C.act w⁻¹ i) (C.act w⁻¹ i)) +
          P.root (P.reflectionPerm (C.act w⁻¹ j) (C.act w⁻¹ j)) := by
      have ht := congrArg L heq
      rw [hbetaRoot, map_neg, hmap, map_add, hmap, hmap, hcancel] at ht
      rw [P.root_reflectionPerm, P.reflection_apply_self,
        P.root_reflectionPerm, P.reflection_apply_self]
      simpa only [neg_neg, neg_add] using congrArg Neg.neg ht
    exact simple_indecomposable b a (hJ ha) _ _ hpI hpJ hadd
  by_contra hnot
  exact simple_not_rootsIn C J hJ beta hbetaSimple hnot hbetaSpan

theorem standardWall_simple (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support)
    (i : I) (hi : i ∈ J) :
    C.act (standardWall C longest J a) i ∈ b.support := by
  let j := P.reflectionPerm (C.act (longest.value J) i) (C.act (longest.value J) i)
  have hj : j ∈ J := longest_negative_simple C longest J hJ i hi
  have hK : insert a J ⊆ b.support := Finset.insert_subset ha hJ
  have hk := longest_negative_simple C longest (insert a J) hK j
    (Finset.mem_insert_of_mem hj)
  have hn : C.act (longest.value (insert a J)) j =
      P.reflectionPerm (C.act (longest.value (insert a J)) (C.act (longest.value J) i))
        (C.act (longest.value (insert a J)) (C.act (longest.value J) i)) := by
    change RootCoxeterLengthR14.rootAction P C.rootWeyl (longest.value (insert a J))
      (P.reflectionPerm (C.act (longest.value J) i) (C.act (longest.value J) i)) = _
    exact rootAction_reflected_self P C.rootWeyl _ _
  have hnn (z : I) : P.reflectionPerm (P.reflectionPerm z z) (P.reflectionPerm z z) = z := by
    apply P.root.injective
    rw [P.root_reflectionPerm, P.reflection_apply_self,
      P.root_reflectionPerm, P.reflection_apply_self, neg_neg]
  rw [hn, hnn] at hk
  have hm : C.act (standardWall C longest J a) i =
      C.act (longest.value (insert a J)) (C.act (longest.value J) i) := by
    simp only [standardWall, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
  rw [hm]
  exact hK hk

theorem standardWall_imageSimple_subset (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    C.imageSimple (standardWall C longest J a) J ⊆ b.support := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact standardWall_simple C longest J hJ a ha j hj

end Feit.CarterLongestSimpleImageR15
