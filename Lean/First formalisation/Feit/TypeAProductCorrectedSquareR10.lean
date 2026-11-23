import Feit.TypeAProductCorrectedPointsR10
import Feit.GroupSchemeProductPointSquareR10

/-! The actual corrected SL product square in matrix coordinates, using
abstract point projections and the represented local word identity. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TypeAProductCorrectedFixedR10
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
open AlgebraicSchemeActionR8 TypeAProductSpecialPointsR10
open GroupSchemeProductNormalizerR8 HomogeneousQuotientProductNaturalityR8
variable (L J I : Type) [Field L] [IsAlgClosed L] [Fintype J]
  [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] [CharP L p]
  (s : Equiv.Perm J) (step : J→ℕ) (graph : J→Bool)
  (perm : J→Equiv.Perm I) (inner : J→GeneralLinearGroup I L)
local notation "Gs" => (fun _ : J=>specialScheme L I)

theorem primalAut_coordinate (g : J→GeneralLinearGroup I L) (j : J) :
    TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm inner g j=
      TypeACorrectedWordPointsR9.localAut J I L p step graph perm inner j (g (s j)) := rfl

theorem matrix_square (x : base L⟶(∏ᶜ Gs).X) :
    (matrixEquiv L J I (x ≫ (schemeWord L J I p s step graph perm inner).hom.hom)).val=
      TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm inner
        (matrixEquiv L J I x).val := by
  funext j
  rw [matrixEquiv_coordinate]
  change SpecialLinearGroup.toGL (specialPointEquiv L I
    (pointProjection L J Gs j (x ≫ (groupMap L J Gs Gs s
      (fun j=>SpecialLinearCorrectedPrimeSchemeR8.morphism L I p
        (step j) (graph j) (perm j) (inner j))).hom.hom)))=_
  rw [GroupSchemeProductPointSquareR10.pointProjection_groupMap,local_point]
  rw [primalAut_coordinate,matrixEquiv_coordinate]

end Feit.TypeAProductCorrectedFixedR10
