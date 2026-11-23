import Feit.CarterBaseTransitivityR15
import Feit.CarterMovedBaseLongestUniquenessR15

/-! Construct longest choices at every actual base from the original-base
choices. Agreement at the original base is proved by reverser uniqueness;
the existence of original subsystem choices remains an explicit intermediate. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSubsystemLongestConstructionR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_reverser (first : StandardLongestChoices C)
    (base : P.Base) (J : Finset I) :
    ∃ u : D.W, ∀ hJ : J ⊆ base.support,
      u ∈ subsystem C J ∧
      ∀ a ∈ C.rootsIn J, base.IsPos a → ¬ base.IsPos (C.act u a) := by
  obtain ⟨w, hw⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  let J0 := C.imageSimple w⁻¹ J
  refine ⟨w * first.value J0 * w⁻¹, ?_⟩
  intro hJ
  have hJ0 : J0 ⊆ b.support :=
    CarterAllBaseLeviGeometryR15.inverse_subset C base w hw J hJ
  have hi : C.imageSimple w J0 = J :=
    CarterAllBaseLeviGeometryR15.image_inverse C w J
  constructor
  · rw [← hi]
    exact conjugate_mem C w J0 _ (first.in_subgroup J0 hJ0)
  · intro a ha hp hn
    let a0 := C.act w⁻¹ a
    have hcancel : C.act w a0 = a := by simp [a0, RootCoordinates.act]
    have ha0 : a0 ∈ C.rootsIn J0 := by
      apply (CarterMovingRootSpanR14.rootsIn_act_iff C J0 w a0).mp
      rwa [hi, hcancel]
    have hp0 : b.IsPos a0 := by
      apply (movedBase_isPos C w b a0).mp
      rwa [hw, hcancel]
    apply first.reverses J0 hJ0 a0 ha0 hp0
    apply (movedBase_isPos C w b (C.act (first.value J0) a0)).mp
    rw [hw]
    simpa [a0, RootCoordinates.act] using hn

def choices (first : StandardLongestChoices C) : SubsystemLongestChoices C where
  value base J := Classical.choose (exists_reverser C first base J)
  in_subgroup base J hJ :=
    (Classical.choose_spec (exists_reverser C first base J) hJ).1
  reverses base J hJ :=
    (Classical.choose_spec (exists_reverser C first base J) hJ).2

theorem choices_original (first : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    (choices C first).value b J = first.value J :=
  CarterLongestUniquenessR15.reverser_unique C J hJ _ _
    ((choices C first).in_subgroup b J hJ) (first.in_subgroup J hJ)
    ((choices C first).reverses b J hJ) (first.reverses J hJ)

theorem wall_original (first : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    wall C (choices C first) b J a = standardWall C first J a := by
  rw [wall, choices_original C first (insert a J) (Finset.insert_subset ha hJ),
    choices_original C first J hJ]
  rfl

end Feit.CarterSubsystemLongestConstructionR15
