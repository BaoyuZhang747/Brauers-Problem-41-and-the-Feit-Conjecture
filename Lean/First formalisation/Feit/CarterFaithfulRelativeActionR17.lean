import Feit.CarterStableWeylCellUniquenessR17
import Feit.CarterRelativePositiveSignsR15
import Feit.CarterRelativeReflectionUniqueR16

/-! The original simple-set stabilizer acts faithfully on the whole quotient
by that simple-root span. Positivity, not a supplied faithful-action premise,
detects the original Weyl element. No Gamma-spanning assertion is needed. -/
noncomputable section
namespace Feit.CarterFaithfulRelativeActionR17
open CarterSplitRootCarrierR14 CarterRelativeActionR14
open CarterAdditiveGalleryR15 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem eq_one_of_relativeEquiv_eq_one (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = J)
    (he : relativeEquiv C J w hw = 1) : w = 1 := by
  apply CarterLongestUniquenessR15.eq_one_of_preserves_positive C w
  intro a ha
  by_cases hmem : a ∈ C.rootsIn J
  · exact CarterPositiveSubsystemTransportR15.isPos_act_of_mem_rootsIn
      C J J hJ hJ w hw a ha hmem
  · have hq : relativeRoot C J a ≠ 0 := by
      intro hz
      apply hmem
      exact (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp hz
    have hsame : relativeRoot C J (C.act w a) = relativeRoot C J a := by
      rw [← relativeEquiv_root C J w hw a, he]
      rfl
    exact (CarterRelativePositiveSignsR15.isPos_iff_of_relativeRoot_eq
      C J hJ a (C.act w a) hq hsame).mpr ha

theorem eq_of_relativeEquiv_eq (J : Finset I) (hJ : J ⊆ b.support)
    (u v : D.W) (hu : C.imageSimple u J = J) (hv : C.imageSimple v J = J)
    (he : relativeEquiv C J u hu = relativeEquiv C J v hv) : u = v := by
  have hi : C.imageSimple v⁻¹ J = J := by
    simpa only [hv] using imageSimple_inv C v J
  have hs : C.imageSimple (u * v⁻¹) J = J := by
    rw [imageSimple_mul, hi, hu]
  apply mul_inv_eq_one.mp
  apply eq_one_of_relativeEquiv_eq_one C J hJ (u * v⁻¹) hs
  apply LinearEquiv.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro x
  change (C.rootSpan J).mkQ ((C.rootWeyl (u * v⁻¹)) • x) = (C.rootSpan J).mkQ x
  rw [← CarterRelativeReflectionUniqueR16.mul_symm_mk C J u v hu hv x, he,
    LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]

end Feit.CarterFaithfulRelativeActionR17
