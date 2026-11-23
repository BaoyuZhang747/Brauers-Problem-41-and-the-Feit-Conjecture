import Feit.CarterAdmissibleRankOneSupportR17
import Feit.CarterRelativeWallDisplacementR16

/-! The second negative root in actual relative-wall conjugation descent.
The coefficient of the admissible root is forced to be negative by original
root signs. No second descent, gallery or reflection-system law is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterWallDescentSignR17
open CarterSplitRootCarrierR14 CarterLongestConjugationR15
open CarterRelativeWallDisplacementR16 CarterAdmissibleRankOneSupportR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem root_displacement_coefficient (J : Finset I) (a : I) (w : D.W)
    (hw : w ∈ subsystem C (insert a J)) (beta : I) :
    ∃ c : ℚ, P.root (C.act w beta) - P.root beta - c • P.root a ∈ C.rootSpan J := by
  have hd := root_sub_mem_rootSpan C (insert a J) w hw beta
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (mkQ_insert_mem_span C J a _ hd)
  refine ⟨c, (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp ?_⟩
  change (C.rootSpan J).mkQ
    (P.root (C.act w beta) - P.root beta - c • P.root a) = 0
  rw [map_sub, map_smul]
  exact sub_eq_zero.mpr hc.symm

theorem displacement_coefficient_neg (J : Finset I) (hJ : J ⊆ b.support)
    (a beta gamma : I) (hapos : b.IsPos a)
    (haout : a ∉ C.rootsIn (insert beta J))
    (hbeta : beta ∈ b.support) (hbetaJ : beta ∉ J)
    (hgamma : ¬ b.IsPos gamma) (c : ℚ)
    (hrel : P.root gamma - P.root beta - c • P.root a ∈ C.rootSpan J) : c < 0 := by
  have hmono : C.rootSpan J ≤ C.rootSpan (insert beta J) :=
    Submodule.span_mono (Set.image_mono (show (J : Set I) ⊆
      ((insert beta J : Finset I) : Set I) from fun i hi => Finset.mem_insert_of_mem hi))
  by_contra hc
  have hc0 : 0 ≤ c := le_of_not_gt hc
  rcases eq_or_lt_of_le hc0 with hz | hp
  · have hzero : c = 0 := hz.symm
    have hr : P.root gamma - (1 : ℚ) • P.root beta ∈ C.rootSpan J := by
      simpa only [hzero, zero_smul, sub_zero, one_smul] using hrel
    exact hgamma ((RootBaseSpanSignsR15.isPos_iff_of_positive_proportional b J hJ
      beta gamma 1 (by norm_num)
      (CarterRelativeWallSignR15.simple_not_rootsIn C J hJ beta hbeta hbetaJ)
      hr).mpr (b.isPos_of_mem_support hbeta))
  · have hr : P.root gamma - c • P.root a ∈ C.rootSpan (insert beta J) := by
      have hb : P.root beta ∈ C.rootSpan (insert beta J) :=
        Submodule.subset_span ⟨beta, Finset.mem_insert_self beta J, rfl⟩
      convert (C.rootSpan (insert beta J)).add_mem (hmono hrel) hb using 1 <;> abel
    exact hgamma ((RootBaseSpanSignsR15.isPos_iff_of_positive_proportional b
      (insert beta J) (Finset.insert_subset hbeta hJ) a gamma c hp haout hr).mpr hapos)

theorem double_wall_negative (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (hJ : J ⊆ b.support) (a beta : I)
    (haJ : a ∉ J) (hadapted : insert a J ⊆ base.support)
    (hapos : b.IsPos a) (hanot : a ∉ b.support)
    (hbeta : beta ∈ b.support) (hbetaJ : beta ∉ J)
    (hneg : ¬ b.IsPos (C.act (wall C longest base J a) beta)) :
    ¬ b.IsPos (C.act (wall C longest b J beta * wall C longest base J a) beta) := by
  have haout := admissible_not_mem_rankOne C base J hJ a beta haJ hadapted
    hapos hanot hbeta hbetaJ
  obtain ⟨c, hc⟩ := root_displacement_coefficient C J a _
    (wall_mem_subsystem C longest base J a hadapted) beta
  have hcneg := displacement_coefficient_neg C J hJ a beta _ hapos haout
    hbeta hbetaJ hneg c hc
  have hmono : C.rootSpan J ≤ C.rootSpan (insert beta J) :=
    Submodule.span_mono (Set.image_mono (show (J : Set I) ⊆
      ((insert beta J : Finset I) : Set I) from fun i hi => Finset.mem_insert_of_mem hi))
  let gamma := C.act (wall C longest b J beta * wall C longest base J a) beta
  have hr : P.root gamma - c • P.root a ∈ C.rootSpan (insert beta J) := by
    have hd := root_sub_mem_rootSpan C (insert beta J) (wall C longest b J beta)
      (wall_mem_subsystem C longest b J beta (Finset.insert_subset hbeta hJ))
      (C.act (wall C longest base J a) beta)
    have hb : P.root beta ∈ C.rootSpan (insert beta J) :=
      Submodule.subset_span ⟨beta, Finset.mem_insert_self beta J, rfl⟩
    have hh := (C.rootSpan (insert beta J)).add_mem
      ((C.rootSpan (insert beta J)).add_mem hd (hmono hc)) hb
    convert hh using 1
    simp only [gamma, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
    abel
  have hrneg : P.root (P.reflectionPerm gamma gamma) - (-c) • P.root a ∈
      C.rootSpan (insert beta J) := by
    rw [P.root_reflectionPerm, P.reflection_apply_self]
    convert (C.rootSpan (insert beta J)).neg_mem hr using 1 <;>
      simp only [neg_smul] <;> abel
  have hp := (RootBaseSpanSignsR15.isPos_iff_of_positive_proportional b
    (insert beta J) (Finset.insert_subset hbeta hJ) a (P.reflectionPerm gamma gamma)
    (-c) (neg_pos.mpr hcneg) haout hrneg).mpr hapos
  exact (CarterGalleryRootCertificatesR14.reflected_self_pos_iff P b gamma).mp hp

end Feit.CarterWallDescentSignR17
