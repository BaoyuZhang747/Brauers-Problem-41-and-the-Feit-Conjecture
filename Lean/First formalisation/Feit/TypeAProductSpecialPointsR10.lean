import Feit.TypeAProductSpecialPointsCoreR10

/-! Canonical full product-SL points in determinant-kernel matrix coordinates.
The component equivalences are named before composition, so coordinate
proofs use their accessors without unfolding the product representation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TypeAProductSpecialPointsR10
attribute [local instance] overFiniteLimits groupFiniteLimits
open AlgebraicSchemeActionR8 GroupSchemeProductNormalizerR8
variable (L J I : Type) [Field L] [Fintype J] [Fintype I] [DecidableEq I]

def tuplePointEquiv : (J → (base L ⟶ (specialScheme L I).X)) ≃*
    (J → SpecialLinearGroup I L) :=
  MulEquiv.piCongrRight (fun _ : J=>specialPointEquiv L I)

theorem tuplePointEquiv_coordinate
    (x : J → (base L ⟶ (specialScheme L I).X)) (j : J) :
    tuplePointEquiv L J I x j=specialPointEquiv L I (x j) := rfl

def matrixEquiv : (base L ⟶ (∏ᶜ fun _ : J=>specialScheme L I).X) ≃*
    determinantTuples L J I :=
  (productEquiv L J (fun _=>specialScheme L I)).trans
    ((tuplePointEquiv L J I).trans (specialTupleEquiv L J I))

theorem matrixEquiv_coordinate
    (x : base L ⟶ (∏ᶜ fun _ : J=>specialScheme L I).X) (j : J) :
    (matrixEquiv L J I x).val j=
      SpecialLinearGroup.toGL (specialPointEquiv L I
        (pointProjection L J (fun _=>specialScheme L I) j x)) := by
  simp only [matrixEquiv,MulEquiv.trans_apply,specialTupleEquiv_coordinate,
    tuplePointEquiv_coordinate,productEquiv_coordinate]

theorem matrixEquiv_symm_coordinate (g : determinantTuples L J I) (j : J) :
    SpecialLinearGroup.toGL (specialPointEquiv L I
      (pointProjection L J (fun _=>specialScheme L I) j ((matrixEquiv L J I).symm g)))=
        g.val j := by
  rw [←matrixEquiv_coordinate,MulEquiv.apply_symm_apply]

end Feit.TypeAProductSpecialPointsR10
