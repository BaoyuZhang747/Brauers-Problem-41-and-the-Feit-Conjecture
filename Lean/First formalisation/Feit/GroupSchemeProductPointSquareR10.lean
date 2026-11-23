import Feit.TypeAProductSpecialPointsCoreR10

/-! A shifted product morphism acts on literal point projections as its
specified component maps. The proof keeps both product carriers abstract. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeProductPointSquareR10
open AlgebraicSchemeActionR8 GroupSchemeProductNormalizerR8
open HomogeneousQuotientProductNaturalityR8
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
variable (L J : Type) [Field L] [Fintype J]
  (G G' : J→Grp (Over (Spec (CommRingCat.of L))))
  (s : J→J) (F : ∀j,G (s j)⟶G' j)

theorem pointProjection_groupMap (x : base L⟶(∏ᶜ G).X) (j : J) :
    pointProjection L J G' j (x ≫ (groupMap L J G G' s F).hom.hom)=
      pointProjection L J G (s j) x ≫ (F j).hom.hom := by
  have hf : (groupMap L J G G' s F).hom.hom ≫ (Pi.π G' j).hom.hom=
      (Pi.π G (s j)).hom.hom ≫ (F j).hom.hom :=
    congrArg (fun f=>f.hom.hom) (groupMap_projection L J G G' s F j)
  change (x ≫ (groupMap L J G G' s F).hom.hom) ≫ (Pi.π G' j).hom.hom=
    (x ≫ (Pi.π G (s j)).hom.hom) ≫ (F j).hom.hom
  rw [Category.assoc,hf,←Category.assoc]

end Feit.GroupSchemeProductPointSquareR10
