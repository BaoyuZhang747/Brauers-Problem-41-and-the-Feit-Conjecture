import Feit.CarterUnipotentNormalizerR16
import Feit.CarterParabolicCardinalityR15
import Feit.CarterRelativeWallSignR15

/-! An actual nontrivial simple-set stabilizer cannot have its chosen lift
inside the original parabolic: it would normalize both positive Levi U and
the radical, hence all U, and have trivial normalizer quotient. -/
noncomputable section
namespace Feit.CarterStableWallOutsideParabolicR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct hroot hgeo pin in
theorem eq_one_of_stable_lift_mem (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hstable : C.imageSimple w J = J)
    (hn : C.representative w ∈ C.parabolic b J) : w = 1 := by
  have hR : C.representative w ∈ Subgroup.normalizer (C.radical b J : Set G) :=
    ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show C.radical b J ≤ C.parabolic b J from le_sup_right)).mp
      (hgeo.full J hJ).normal) hn
  have hRC : C.conjugate (C.representative w) (C.radical b J) = C.radical b J :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hR
  have hV := CarterParabolicCardinalityR15.positiveLeviU_conjugate
    C hBN hroot J J hJ hJ w hstable
  have hU : C.conjugate (C.representative w) D.U = D.U := by
    rw [← positiveLeviU_sup_radical C hBN hproduct J]
    change (positiveLeviU C J ⊔ C.radical b J).map
      (MulAut.conj (C.representative w)).toMonoidHom = _
    rw [Subgroup.map_sup]
    change C.conjugate (C.representative w) (positiveLeviU C J) ⊔
      C.conjugate (C.representative w) (C.radical b J) = _
    rw [hV, hRC]
  have hq := CarterUnipotentNormalizerR16.quotient_eq_one_of_normalizes_U
    C pin hproduct hBN (C.lift w) (Subgroup.mem_normalizer_iff_map_conj_eq.mpr hU)
  simpa only [C.lift_quotient] using hq

theorem standardWall_ne_one (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J) : standardWall C longest J a ≠ 1 := by
  intro he
  have hn := CarterRelativeWallSignR15.standardWall_negative C longest J hJ a ha haJ
  rw [he] at hn
  have hp : b.IsPos (C.act 1 a) := by
    simpa only [RootCoordinates.act, map_one, Equiv.Perm.one_apply] using
      b.isPos_of_mem_support ha
  exact hn hp

include hBN hproduct hroot hgeo pin in
theorem representative_not_mem (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J)
    (hstable : C.imageSimple (standardWall C longest J a) J = J) :
    C.representative (standardWall C longest J a) ∉ C.parabolic b J := by
  intro hn
  exact standardWall_ne_one C longest J hJ a ha haJ
    (eq_one_of_stable_lift_mem C hBN hproduct hroot hgeo pin J hJ _ hstable hn)

end Feit.CarterStableWallOutsideParabolicR16
