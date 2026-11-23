import Feit.CarterSimpleLiftLeviR16

/-! The literal original relative-wall representative lies in the larger
root-generated Levi. Both longest factors belong to its original subsystem;
the already proved normalizer recognition supplies actual group membership. -/
noncomputable section
open scoped Classical
namespace Feit.CarterWallLeviMembershipR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem standardWall_mem_subsystem (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    standardWall C longest J a ∈ subsystem C (insert a J) := by
  have hsub : subsystem C J ≤ subsystem C (insert a J) := by
    apply Subgroup.closure_mono
    rintro w ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
  exact (subsystem C (insert a J)).mul_mem
    (longest.in_subgroup (insert a J) (Finset.insert_subset ha hJ))
    (hsub (longest.in_subgroup J hJ))

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)

include hBN hroot pin hproduct hgeo in
theorem representative_wall_mem_levi (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    C.representative (standardWall C longest J a) ∈ C.levi (insert a J) := by
  change ((C.lift (standardWall C longest J a)) : G) ∈ C.levi (insert a J)
  apply CarterSimpleLiftLeviR16.normalizer_mem_levi C hBN hroot pin hproduct hgeo
    (insert a J) (Finset.insert_subset ha hJ)
  rw [C.lift_quotient]
  exact standardWall_mem_subsystem C longest J hJ a ha

end Feit.CarterWallLeviMembershipR16
