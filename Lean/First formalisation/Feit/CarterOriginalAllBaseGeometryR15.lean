import Feit.CarterAllBaseLeviGeometryR15
import Feit.CarterBaseTransitivityR15
import Feit.CarterOriginalBaseLeviSplitsR14

/-! All-base geometry from exactly the original-base Carter facts. Actual
base transitivity discharges the intermediate transport obligation. -/
noncomputable section
namespace Feit.CarterOriginalAllBaseGeometryR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem geometry_of_standard_splits {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C) :
    LeviGeometry C :=
  CarterAllBaseLeviGeometryR15.geometry C hBN hroot hgeo
    (CarterBaseTransitivityR15.exists_movedBase C)

theorem geometry_of_original_facts {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviFacts C) :
    LeviGeometry C :=
  geometry_of_standard_splits C hBN hroot
    (CarterOriginalBaseLeviSplitsR14.standardLeviSplits hgeo)

end Feit.CarterOriginalAllBaseGeometryR15
