import Feit.CarterPositiveSubsystemTransportR15
import Feit.CarterRankOneSignTransferR15
import Feit.CarterAdmissibleRelativeRootR15

/-! An admissible positive root which is not an original simple root has
support outside every original one-root extension of J. This is the concrete
coefficient prerequisite for the two-sided wall conjugation descent. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissibleRankOneSupportR17
open CarterSplitRootCarrierR14 RootPositiveSpanSummandsR15

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]

theorem isPos_of_positive_simple_span (base target : P.Base)
    (J : Finset I) (hJ : J ⊆ base.support)
    (hpos : ∀ i ∈ J, target.IsPos i) (a : I) (ha : base.IsPos a)
    (hspan : P.root a ∈ Submodule.span ℚ (P.root '' (J : Set I))) :
    target.IsPos a := by
  have hs (i : I) (hi : i ∈ base.support)
      (hm : P.root i ∈ Submodule.span ℚ (P.root '' (J : Set I))) :
      target.IsPos i :=
    hpos i (CarterPositiveSubsystemTransportR15.mem_simple_of_mem_span base J hJ i hi hm)
  have aux : base.IsPos a ∧
      (P.root a ∈ Submodule.span ℚ (P.root '' (J : Set I)) → target.IsPos a) := by
    apply ha.induction_on_add
    · intro i hi
      exact ⟨base.isPos_of_mem_support hi, hs i hi⟩
    · intro i j k heq hi hj
      have hjpos : base.IsPos j := base.isPos_of_mem_support hj
      refine ⟨hi.1.add hjpos heq, ?_⟩
      intro hm
      have hh := positive_summands_mem_span base J hJ i j k hi.1 hjpos heq hm
      exact (hi.2 hh.1).add (hs j hj hh.2) heq
  exact aux.2 hspan

theorem simple_mem_support_of_positive_span (base target : P.Base)
    (J : Finset I) (hJ : J ⊆ base.support)
    (hpos : ∀ i ∈ J, target.IsPos i) (a : I)
    (ha : a ∈ target.support) (hapos : base.IsPos a)
    (hspan : P.root a ∈ Submodule.span ℚ (P.root '' (J : Set I))) :
    a ∈ base.support := by
  apply mem_support_of_indecomposable base a hapos
  intro i j hi hj heq
  have hh := positive_summands_mem_span base J hJ i j a hi hj heq hspan
  exact simple_indecomposable target a ha i j
    (isPos_of_positive_simple_span base target J hJ hpos i hi hh.1)
    (isPos_of_positive_simple_span base target J hJ hpos j hj hh.2) heq

variable {G : Type*} [Group G] [Fintype G]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem admissible_eq_simple_of_mem_rankOne (base : P.Base)
    (J : Finset I) (hJ : J ⊆ b.support) (a beta : I)
    (haJ : a ∉ J) (hadapted : insert a J ⊆ base.support)
    (hapos : b.IsPos a) (hbeta : beta ∈ b.support) (hbetaJ : beta ∉ J)
    (hin : a ∈ C.rootsIn (insert beta J)) : a = beta := by
  have hout := CarterAdmissibleRelativeRootR15.root_not_mem_span C base J a haJ hadapted
  obtain ⟨s, hs, hrel⟩ := CarterRankOneSignTransferR15.positive_proportional_in_insert
    C J hJ beta hbeta a hapos hin hout
  have hback : P.root beta - s⁻¹ • P.root a ∈ C.rootSpan J := by
    have h := (C.rootSpan J).smul_mem s⁻¹ hrel
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at h
    simpa only [neg_sub] using (C.rootSpan J).neg_mem h
  have hJa : J ⊆ base.support := (Finset.subset_insert a J).trans hadapted
  have hbetaPos : base.IsPos beta :=
    (RootBaseSpanSignsR15.isPos_iff_of_positive_proportional base J hJa a beta
      s⁻¹ (inv_pos.mpr hs) hout hback).mpr
        (base.isPos_of_mem_support (hadapted (Finset.mem_insert_self a J)))
  have hmono : C.rootSpan J ≤ C.rootSpan (insert a J) :=
    Submodule.span_mono (Set.image_mono (show (J : Set I) ⊆ ((insert a J : Finset I) : Set I) from
      fun i hi => Finset.mem_insert_of_mem hi))
  have hbetaSpan : P.root beta ∈ C.rootSpan (insert a J) := by
    have hr : s⁻¹ • P.root a ∈ C.rootSpan (insert a J) :=
      (C.rootSpan (insert a J)).smul_mem _
        (Submodule.subset_span ⟨a, Finset.mem_insert_self a J, rfl⟩)
    simpa only [sub_add_cancel] using (C.rootSpan (insert a J)).add_mem (hmono hback) hr
  have hall : ∀ i ∈ insert a J, b.IsPos i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hapos
    · exact b.isPos_of_mem_support (hJ hi)
  have hbetaBase := simple_mem_support_of_positive_span base b (insert a J)
    hadapted hall beta hbeta hbetaPos hbetaSpan
  have hmem := CarterPositiveSubsystemTransportR15.mem_simple_of_mem_span
    base (insert a J) hadapted beta hbetaBase hbetaSpan
  rcases Finset.mem_insert.mp hmem with heq | hj
  · exact heq.symm
  · exact (hbetaJ hj).elim

theorem admissible_not_mem_rankOne (base : P.Base)
    (J : Finset I) (hJ : J ⊆ b.support) (a beta : I)
    (haJ : a ∉ J) (hadapted : insert a J ⊆ base.support)
    (hapos : b.IsPos a) (hanot : a ∉ b.support)
    (hbeta : beta ∈ b.support) (hbetaJ : beta ∉ J) :
    a ∉ C.rootsIn (insert beta J) := by
  intro hin
  have heq := admissible_eq_simple_of_mem_rankOne C base J hJ a beta haJ hadapted
    hapos hbeta hbetaJ hin
  exact hanot (heq.symm ▸ hbeta)

end Feit.CarterAdmissibleRankOneSupportR17
