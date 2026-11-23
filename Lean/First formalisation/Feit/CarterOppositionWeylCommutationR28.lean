import Feit.CarterOppositionQuotientR24
import Feit.CarterFaithfulRelativeActionR17

/-! The actual opposition element commutes with every original distinguished
normalizer of J. Only actions on relative roots are compared; no assertion that
these roots span the whole ambient quotient is used. This is the Weyl step in
the opposite-pair multiplicity-algebra argument, not operator centrality. -/
noncomputable section
namespace Feit.CarterOppositionWeylCommutationR28
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterOppositionQuotientR24
open CarterAdditiveGalleryR15 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

private theorem eq_one_of_relative_roots_fixed (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = J)
    (he : ∀ a : I, relativeRoot C J (C.act w a) = relativeRoot C J a) : w = 1 := by
  apply CarterLongestUniquenessR15.eq_one_of_preserves_positive C w
  intro a ha
  by_cases hmem : a ∈ C.rootsIn J
  · exact CarterPositiveSubsystemTransportR15.isPos_act_of_mem_rootsIn
      C J J hJ hJ w hw a ha hmem
  · have hq : relativeRoot C J a ≠ 0 := by
      intro hz
      apply hmem
      exact (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp hz
    exact (CarterRelativePositiveSignsR15.isPos_iff_of_relativeRoot_eq
      C J hJ a (C.act w a) hq (he a)).mpr ha

private theorem eq_of_relative_root_actions (J : Finset I) (hJ : J ⊆ b.support)
    (u v : D.W) (hu : C.imageSimple u J = J) (hv : C.imageSimple v J = J)
    (he : ∀ a : I, relativeRoot C J (C.act u a) = relativeRoot C J (C.act v a)) :
    u = v := by
  have hi : C.imageSimple v⁻¹ J = J := by
    simpa only [hv] using imageSimple_inv C v J
  have hs : C.imageSimple (u * v⁻¹) J = J := by
    rw [imageSimple_mul, hi, hu]
  apply mul_inv_eq_one.mp
  apply eq_one_of_relative_roots_fixed C J hJ (u * v⁻¹) hs
  intro a
  have h := he (C.act v⁻¹ a)
  simpa [RootCoordinates.act] using h

theorem opposition_commutes (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support)
    (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
    (w : D.W) (hw : C.imageSimple w J = J) :
    Commute (opposition C longest J) w := by
  have hd : C.imageSimple (opposition C longest J) J = J :=
    opposition_imageSimple C longest J hJ hminus
  have hdw : C.imageSimple (opposition C longest J * w) J = J := by
    rw [imageSimple_mul, hw, hd]
  have hwd : C.imageSimple (w * opposition C longest J) J = J := by
    rw [imageSimple_mul, hd, hw]
  show opposition C longest J * w = w * opposition C longest J
  apply eq_of_relative_root_actions C J hJ _ _ hdw hwd
  intro a
  have hdwa : C.act (opposition C longest J * w) a =
      C.act (opposition C longest J) (C.act w a) := by
    simp only [RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
  have hwda : C.act (w * opposition C longest J) a =
      C.act w (C.act (opposition C longest J) a) := by
    simp only [RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
  rw [hdwa, hwda, opposition_relativeRoot C longest J hJ hminus]
  have h := congrArg (relativeEquiv C J w hw)
    (opposition_relativeRoot C longest J hJ hminus a)
  rw [relativeEquiv_root, map_neg, relativeEquiv_root] at h
  exact h.symm

end Feit.CarterOppositionWeylCommutationR28
