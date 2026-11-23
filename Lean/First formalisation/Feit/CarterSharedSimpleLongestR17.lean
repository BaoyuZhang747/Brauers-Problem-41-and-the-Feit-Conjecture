import Feit.CarterAdmissibleRankOneSupportR17
import Feit.CarterLongestUniquenessR15

/-! The same subsystem longest and relative wall at bases sharing its simple
roots. Positivity agrees on their span by actual positive-root expansion. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSharedSimpleLongestR17
open CarterSplitRootCarrierR14 CarterAdmissibleRankOneSupportR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem isPos_iff_on_shared_span (base : P.Base) (J : Finset I)
    (hJ : J ⊆ b.support) (hbase : J ⊆ base.support)
    (a : I) (ha : a ∈ C.rootsIn J) : base.IsPos a ↔ b.IsPos a := by
  constructor
  · intro hp
    exact isPos_of_positive_simple_span base b J hbase
      (fun i hi => b.isPos_of_mem_support (hJ hi)) a hp ha
  · intro hp
    exact isPos_of_positive_simple_span b base J hJ
      (fun i hi => base.isPos_of_mem_support (hbase hi)) a hp ha

theorem longest_eq_of_shared_support (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (hJ : J ⊆ b.support) (hbase : J ⊆ base.support) :
    longest.value base J = longest.value b J := by
  apply CarterLongestUniquenessR15.reverser_unique C J hJ _ _
    (longest.in_subgroup base J hbase) (longest.in_subgroup b J hJ)
  · intro a ha hp hbad
    have hmem : C.act (longest.value base J) a ∈ C.rootsIn J :=
      ((CarterRelativeWallSignR15.closure_preserves C J hJ _
        (longest.in_subgroup base J hbase)).1 J (fun _ h => h) a).mpr ha
    exact longest.reverses base J hbase a ha
      ((isPos_iff_on_shared_span C base J hJ hbase a ha).mpr hp)
      ((isPos_iff_on_shared_span C base J hJ hbase _ hmem).mpr hbad)
  · exact longest.reverses b J hJ

theorem wall_eq_of_shared_support (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I)
    (hJ : insert a J ⊆ b.support) (hbase : insert a J ⊆ base.support) :
    wall C longest base J a = wall C longest b J a := by
  rw [wall, wall,
    longest_eq_of_shared_support C longest base (insert a J) hJ hbase,
    longest_eq_of_shared_support C longest base J
      ((Finset.subset_insert a J).trans hJ) ((Finset.subset_insert a J).trans hbase)]

end Feit.CarterSharedSimpleLongestR17
