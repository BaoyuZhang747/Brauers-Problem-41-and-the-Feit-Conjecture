import Feit.TypeAProductCorrectedSquareR10
import Feit.TypeASubgroupIntersectionEquivR10

/-! The literal determinant-one fixed-point restriction of the actual
corrected product point square. Product geometry and subgroup restriction
are supplied by separately checked definitions and lemmas. -/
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

theorem fixed_iff (x : base L ⟶ (∏ᶜ Gs).X) :
    x∈GroupSchemeFixedPointActionR8.fixedPoints L
      (schemeWord L J I p s step graph perm inner) ↔
    (matrixEquiv L J I x).val∈LangFixedTransporterR3.fixedSubgroup
      (TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm inner) := by
  change (x ≫ (schemeWord L J I p s step graph perm inner).hom.hom=x) ↔ _
  constructor
  · intro hx
    have h := congrArg (fun y=>(matrixEquiv L J I y).val) hx
    rw [matrix_square] at h
    exact h
  · intro hx
    apply (matrixEquiv L J I).injective
    apply Subtype.ext
    rw [matrix_square]
    exact hx

def fixedEquiv :
    (LangFixedTransporterR3.fixedSubgroup
      (TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm inner) ⊓
        determinantTuples L J I : Subgroup (J→GeneralLinearGroup I L)) ≃*
    GroupSchemeFixedPointActionR8.fixedPoints L
      (schemeWord L J I p s step graph perm inner) :=
  TypeASubgroupIntersectionEquivR10.intersectionEquiv (matrixEquiv L J I).symm
    (LangFixedTransporterR3.fixedSubgroup
      (TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm inner))
    (GroupSchemeFixedPointActionR8.fixedPoints L
      (schemeWord L J I p s step graph perm inner)) (by
        intro x
        rw [fixed_iff,MulEquiv.apply_symm_apply])

theorem fixedEquiv_coordinate
    (x : (LangFixedTransporterR3.fixedSubgroup
      (TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm inner) ⊓
        determinantTuples L J I : Subgroup (J→GeneralLinearGroup I L))) (j : J) :
    SpecialLinearGroup.toGL (specialPointEquiv L I (pointProjection L J Gs j
      (fixedEquiv L J I p s step graph perm inner x).val))=x.val j := by
  rw [fixedEquiv,TypeASubgroupIntersectionEquivR10.intersectionEquiv_value]
  exact matrixEquiv_symm_coordinate L J I ⟨x.val,x.property.2⟩ j

end Feit.TypeAProductCorrectedFixedR10
