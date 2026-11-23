import Feit.TypeAProductCorrectedFixedR10
import Feit.TypeAOriginalLeviProductSquareR9
import Feit.GroupSchemeProductAutPointR10

/-! Literal C0 conjugation and its matrix coordinates on the SL product. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductConjugateFixedR10
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open TypeAProductSpecialPointsR10 GroupSchemeProductNormalizerR8

variable (L J I : Type) [Field L] [IsAlgClosed L] [Fintype J]
  [Fintype I] [DecidableEq I] (C : GeneralLinearGroup I L)
local notation "G" => specialScheme L I
local notation "Gs" => (fun _ : J=>G)

def conjugation : CategoryTheory.Aut (∏ᶜ Gs) :=
  FiniteProductAutomorphismActionR8.automorphism Gs
    (fun _=>SpecialLinearInnerSchemeR8.schemeIso L I C)

theorem conjugation_hom : (conjugation L J I C).hom=
    HomogeneousQuotientFiniteProductR8.inclusion L J Gs Gs
      (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L I C).hom) := by
  apply Pi.hom_ext
  intro j
  change (FiniteProductAutomorphismActionR8.automorphism Gs
    (fun _=>SpecialLinearInnerSchemeR8.schemeIso L I C)).hom ≫ Pi.π Gs j = _
  rw [FiniteProductAutomorphismActionR8.automorphism_projection,
    HomogeneousQuotientFiniteProductR8.inclusion_projection]

theorem inner_point (x : base L ⟶ (G).X) :
    SpecialLinearGroup.toGL (specialPointEquiv L I
      (x ≫ (SpecialLinearInnerSchemeR8.schemeIso L I C).hom.hom.hom))=
      C*SpecialLinearGroup.toGL (specialPointEquiv L I x)*C⁻¹ := by
  simp only [TypeASpecialPointNaturalityR10.specialPointEquiv_apply]
  rw [TypeASpecialPointNaturalityR10.pointEquiv_symm_natural]
  rw [SpecialLinearFrobeniusConjugacySchemeR8.inner_point,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearCorrectedPrimeSchemeR8.baseMatrix_self]

theorem conjugation_coordinate (x : base L ⟶ (∏ᶜ Gs).X) (j : J) :
    (matrixEquiv L J I (pointAut L (conjugation L J I C) x)).val j=
      C*(matrixEquiv L J I x).val j*C⁻¹ := by
  rw [matrixEquiv_coordinate,matrixEquiv_coordinate]
  change SpecialLinearGroup.toGL (specialPointEquiv L I
    (pointProjection L J Gs j
      (pointAut L (FiniteProductAutomorphismActionR8.automorphism Gs
        (fun _=>SpecialLinearInnerSchemeR8.schemeIso L I C)) x)))=_
  rw [GroupSchemeProductAutPointR10.pointProjection_automorphism]
  exact inner_point L I C (pointProjection L J Gs j x)

end Feit.TypeAProductConjugateFixedR10
