import Feit.TypeAProductCorrectedFixedR10
import Feit.TypeAOriginalLeviProductSquareR9
import Feit.TypeAProductConjugationPointsR10
import Feit.GroupSchemeConjugateFixedEquivR10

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

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (s : Equiv.Perm J) (step : J→ℕ) (graph : J→Bool)
  (perm : J→Equiv.Perm I) (Y R : J→GeneralLinearGroup I L)
  (hres : ∀j,C⁻¹*Y j*StandardUnitaryMatrixActionsR7.matrixAction L
    (iterateFrobeniusEquiv L p (step j)) (graph j) C=
      R j*MatrixPermutationConjugationR3.permutationUnit L (perm j))
local notation "norm" => TypeAProductCorrectedFixedR10.schemeWord L J I p s step graph perm R
local notation "orig" => TypeAProductCorrectedFixedR10.schemeWord L J I p s step graph (fun _=>1) Y

include hres in
theorem scheme_square : (conjugation L J I C).hom ≫ orig=norm ≫ (conjugation L J I C).hom := by
  rw [conjugation_hom]
  exact HomogeneousQuotientProductNaturalityR8.inclusion_square L J Gs Gs Gs Gs
    (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L I C).hom)
    (fun _=>(SpecialLinearInnerSchemeR8.schemeIso L I C).hom) s
    (fun j=>SpecialLinearCorrectedPrimeSchemeR8.morphism L I p (step j) (graph j) 1 (Y j))
    (fun j=>SpecialLinearCorrectedPrimeSchemeR8.morphism L I p (step j) (graph j) (perm j) (R j))
    (fun j=>TypeAOriginalLeviProductSquareR9.component_scheme_square
      L I p (step j) (graph j) (perm j) C (Y j) (R j) (hres j))

def fixedEquiv :
    (LangFixedTransporterR3.fixedSubgroup
      (TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm R) ⊓
        determinantTuples L J I : Subgroup (J→GeneralLinearGroup I L)) ≃* fixedPoints L orig :=
  (TypeAProductCorrectedFixedR10.fixedEquiv L J I p s step graph perm R).trans
    (schemeFixedEquiv L (conjugation L J I C) norm orig
      (scheme_square L J I C p s step graph perm Y R hres))

theorem fixedEquiv_coordinate
    (x : (LangFixedTransporterR3.fixedSubgroup
      (TypeACorrectedWordPointsR9.primalAut J I L p s step graph perm R) ⊓
        determinantTuples L J I : Subgroup (J→GeneralLinearGroup I L))) (j : J) :
    SpecialLinearGroup.toGL (specialPointEquiv L I (pointProjection L J Gs j
      (fixedEquiv L J I C p s step graph perm Y R hres x).val))=C*x.val j*C⁻¹ := by
  rw [fixedEquiv,MulEquiv.trans_apply,schemeFixedEquiv_value]
  change (matrixEquiv L J I (pointAut L (conjugation L J I C)
    (TypeAProductCorrectedFixedR10.fixedEquiv L J I p s step graph perm R x).val)).val j=_
  rw [conjugation_coordinate]
  rw [matrixEquiv_coordinate,TypeAProductCorrectedFixedR10.fixedEquiv_coordinate]

end Feit.TypeAProductConjugateFixedR10
