import Feit.TypeAProductSpecialPointsR10
import Feit.TypeASpecialPointNaturalityR10
import Feit.TypeACorrectedWordPointsR9
import Feit.SpecialLinearCorrectedPrimeSchemeR8
import Feit.GroupSchemeFixedPointActionR8

/-! The actual corrected product scheme word and represented local SL
point formula. Product fixed-point consequences are proved separately. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductCorrectedFixedR10
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
open AlgebraicSchemeActionR8 TypeAProductSpecialPointsR10
open GroupSchemeProductNormalizerR8 HomogeneousQuotientProductNaturalityR8
variable (L J I : Type) [Field L] [IsAlgClosed L] [Fintype J]
  [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] [CharP L p]
  (s : Equiv.Perm J) (step : J→ℕ) (graph : J→Bool)
  (perm : J→Equiv.Perm I) (inner : J→GeneralLinearGroup I L)
local notation "G" => specialScheme L I
local notation "Gs" => (fun _ : J=>G)

/-- The actual shifted product of represented corrected SL words. -/
def schemeWord : End (∏ᶜ Gs) :=
  groupMap L J Gs Gs s (fun j=>SpecialLinearCorrectedPrimeSchemeR8.morphism
    L I p (step j) (graph j) (perm j) (inner j))

theorem local_point (j : J) (x : base L ⟶ (G).X) :
    SpecialLinearGroup.toGL (specialPointEquiv L I
      (x ≫ (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p (step j)
        (graph j) (perm j) (inner j)).hom.hom))=
    TypeACorrectedWordPointsR9.localAut J I L p step graph perm inner j
      (SpecialLinearGroup.toGL (specialPointEquiv L I x)) := by
  simp only [TypeASpecialPointNaturalityR10.specialPointEquiv_apply]
  rw [TypeASpecialPointNaturalityR10.pointEquiv_symm_natural]
  exact SpecialLinearCorrectedPrimeSchemeR8.base_point L I p
    (step j) (graph j) (perm j) (inner j)
    ((AlgebraicSchemeBasePointsR8.pointEquiv L (specialScheme L I)).symm x)

end Feit.TypeAProductCorrectedFixedR10
