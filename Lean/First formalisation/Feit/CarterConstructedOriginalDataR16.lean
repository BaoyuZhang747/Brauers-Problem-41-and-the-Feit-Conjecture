import Feit.CarterConstructedLongestFactsR15
import Feit.CarterOriginalAllBaseGeometryR15

/-! Assemble the original Carter data for the actual constructed longest
choices. The five original closed implications remain explicit hypotheses;
no all-base geometry, longest choice, gallery or period is an input. -/
noncomputable section
namespace Feit.CarterConstructedOriginalDataR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterConstructedLongestFactsR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D) {p : ℕ}

theorem original_geometry (hstruct : StructuralDomain C p)
    (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p) :
    LeviGeometry C := by
  exact CarterOriginalAllBaseGeometryR15.geometry_of_original_facts C
    hstruct.2.2.2.2.1 (hroot hstruct) (hlevi hstruct)

theorem original_fixed_facts (hstruct : StructuralDomain C p)
    (htwo : FixedBaseTwoSignature C p)
    (hunramified : FixedBaseUnramifiedSignature C p)
    (hequal : FixedBaseEqualDegreeSignature C p) (hgeo : LeviGeometry C) :
    FixedBaseTwoConstituents C (standardGeometry C hgeo)
        (standardLongest C (allBaseChoices C)) ∧
      FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
        (standardLongest C (allBaseChoices C)) ∧
      FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
        (standardLongest C (allBaseChoices C)) := by
  let first := CarterStandardLongestConstructionR15.choices C
  exact ⟨fixed_two C (standardGeometry C hgeo) first
      (htwo hstruct (standardGeometry C hgeo) first),
    fixed_unramified C (standardGeometry C hgeo) first
      (hunramified hstruct (standardGeometry C hgeo) first),
    fixed_equal_degree C (standardGeometry C hgeo) first
      (hequal hstruct (standardGeometry C hgeo) first)⟩

end Feit.CarterConstructedOriginalDataR16
