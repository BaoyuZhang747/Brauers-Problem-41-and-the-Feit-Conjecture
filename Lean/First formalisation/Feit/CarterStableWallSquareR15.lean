import Feit.CarterRelativeWallInverseR15
import Feit.CarterRepresentativeDefectR15

/-! A standard relative wall stabilizing its original simple set is an
involution. Its literal chosen representative therefore has square in the
original torus and Levi, without a multiplicative-section hypothesis. -/
noncomputable section
namespace Feit.CarterStableWallSquareR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeWallSignR15 CarterRelativeWallInverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem inverse_eq (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J)
    (hstable : C.imageSimple (standardWall C longest J a) J = J) :
    (standardWall C longest J a)⁻¹ = standardWall C longest J a := by
  classical
  have hi := standardWall_inverse C longest J hJ a ha haJ
  have hs := (standardWall_missing_root C longest J hJ a ha haJ).2.2
  rw [hstable] at hi hs
  change _ = longest.value (insert (opposition C longest (insert a J) a) J) *
    longest.value J at hi
  rw [hs] at hi
  exact hi

theorem square_eq_one (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J)
    (hstable : C.imageSimple (standardWall C longest J a) J = J) :
    standardWall C longest J a ^ 2 = 1 := by
  have hi := inverse_eq C longest J hJ a ha haJ hstable
  calc
    standardWall C longest J a ^ 2 =
        (standardWall C longest J a)⁻¹ * standardWall C longest J a := by
      rw [pow_two, hi]
    _ = 1 := inv_mul_cancel _

theorem representative_square_mem (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J)
    (hstable : C.imageSimple (standardWall C longest J a) J = J) :
    C.representative (standardWall C longest J a) ^ 2 ∈ D.T ∧
      C.representative (standardWall C longest J a) ^ 2 ∈ C.levi J := by
  have ht := CarterRepresentativeDefectR15.power_mem_torus C _ 2
    (square_eq_one C longest J hJ a ha haJ hstable)
  exact ⟨ht, CarterRepresentativeDefectR15.torus_le_levi C J ht⟩

end Feit.CarterStableWallSquareR15
