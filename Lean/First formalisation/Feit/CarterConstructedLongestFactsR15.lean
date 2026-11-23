import Feit.CarterStandardLongestConstructionR15
import Feit.CarterSubsystemLongestConstructionR15
import Feit.CarterOffGammaRawReverseR15

/-! The actual constructed all-base longest choices agree with any original
choices on valid simple subsets. The three original fixed-base hypotheses
therefore transfer without a new equality or longest-existence assumption. -/
noncomputable section
open scoped Classical
namespace Feit.CarterConstructedLongestFactsR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def allBaseChoices : SubsystemLongestChoices C :=
  CarterSubsystemLongestConstructionR15.choices C
    (CarterStandardLongestConstructionR15.choices C)

theorem value_original_eq (first : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) :
    (allBaseChoices C).value b J = first.value J := by
  change (CarterSubsystemLongestConstructionR15.choices C
    (CarterStandardLongestConstructionR15.choices C)).value b J = _
  rw [CarterSubsystemLongestConstructionR15.choices_original C _ J hJ]
  exact CarterLongestUniquenessR15.longest_choices_equal C _ first J hJ

theorem wall_original_eq (first : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    wall C (allBaseChoices C) b J a = standardWall C first J a := by
  rw [wall, value_original_eq C first (insert a J) (Finset.insert_subset ha hJ),
    value_original_eq C first J hJ]
  rfl

theorem restricted_wall_eq (first : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    standardWall C (standardLongest C (allBaseChoices C)) J a =
      standardWall C first J a :=
  wall_original_eq C first J hJ a ha

theorem fixed_two (hgeo : StandardLeviSplits C) (first : StandardLongestChoices C)
    (htwo : FixedBaseTwoConstituents C hgeo first) :
    FixedBaseTwoConstituents C hgeo (standardLongest C (allBaseChoices C)) := by
  intro J a ha haJ hK d rho hirr hcusp hpair
  have hJ : J ⊆ b.support := (Finset.subset_insert a J).trans hK
  apply htwo J a ha haJ hK d rho hirr hcusp
  simpa only [restricted_wall_eq C first J hJ a ha] using hpair

theorem fixed_unramified (hgeo : StandardLeviSplits C) (first : StandardLongestChoices C)
    (hunramified : FixedBaseUnramifiedRawReverse C hgeo first) :
    FixedBaseUnramifiedRawReverse C hgeo (standardLongest C (allBaseChoices C)) := by
  intro J K hJ hK a ha haJ d rho hirr hcusp
  dsimp only
  rw [restricted_wall_eq C first J hJ a ha]
  exact hunramified J K hJ hK a ha haJ d rho hirr hcusp

theorem fixed_equal_degree (hgeo : StandardLeviSplits C) (first : StandardLongestChoices C)
    (hequal : FixedBaseEqualDegreeRawReverse C hgeo first) :
    FixedBaseEqualDegreeRawReverse C hgeo (standardLongest C (allBaseChoices C)) := by
  intro J hJ a ha haJ hK d rho hirr hcusp
  dsimp only
  rw [restricted_wall_eq C first J hJ a ha]
  exact hequal J hJ a ha haJ hK d rho hirr hcusp

end Feit.CarterConstructedLongestFactsR15
