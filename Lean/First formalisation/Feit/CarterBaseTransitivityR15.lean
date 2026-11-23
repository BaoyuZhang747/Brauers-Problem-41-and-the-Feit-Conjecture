import Feit.CarterBasePositiveTransportR15
import Feit.RootBasePositiveDeterminationR15

/-! Every actual rational root base is an actual Weyl transport of the original
base. Positivity transport and base determination are both proved internally. -/
noncomputable section
namespace Feit.CarterBaseTransitivityR15
open CarterSplitRootCarrierR14 CarterTransportedBaseR15
open CarterBasePositiveTransportR15 RootBasePositiveDeterminationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_movedBase (target : P.Base) :
    ∃ w : D.W, movedBase C w b = target := by
  obtain ⟨w, hw⟩ := exists_positive_transport C target
  refine ⟨w, eq_of_isPos_iff _ _ ?_⟩
  intro a
  obtain ⟨i, rfl⟩ := (C.act w).surjective a
  exact (movedBase_isPos C w b i).trans (hw i).symm

end Feit.CarterBaseTransitivityR15
