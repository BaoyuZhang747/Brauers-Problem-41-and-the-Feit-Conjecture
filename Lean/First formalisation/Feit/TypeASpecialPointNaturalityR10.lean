import Feit.TypeAProductSpecialPointsCoreR10

/-! Inverse base-point naturality and the literal SL matrix accessor,
proved without expanding a concrete corrected product morphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TypeASpecialPointNaturalityR10
open AlgebraicSchemeActionR8 AlgebraicSchemeBasePointsR8 TypeAProductSpecialPointsR10
variable (L : Type) [Field L]

theorem pointEquiv_symm_natural
    {G Q : Grp (Over (Spec (CommRingCat.of L)))} (f : G⟶Q) (x : base L⟶G.X) :
    (pointEquiv L Q).symm (x ≫ f.hom.hom)=
      (pointEquiv L G).symm x ≫ f.hom.hom := by
  change (baseIso L).inv ≫ (x ≫ f.hom.hom)=((baseIso L).inv ≫ x) ≫ f.hom.hom
  exact (Category.assoc _ _ _).symm

variable (I : Type) [Fintype I] [DecidableEq I]
theorem specialPointEquiv_apply (x : base L⟶(specialScheme L I).X) :
    specialPointEquiv L I x=SpecialLinearAmbientSchemeR6.ambientPointEquiv L I
      (CommAlgCat.of L L) ((pointEquiv L (specialScheme L I)).symm x) := rfl

end Feit.TypeASpecialPointNaturalityR10
