import Feit.FiniteProductAutomorphismActionR8
import Feit.GroupSchemeProductNormalizerR8
import Feit.GroupSchemeFixedPointActionR8

/-! The point projection of a literal componentwise product automorphism.
The family of group schemes remains abstract in the proof. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeProductAutPointR10
open AlgebraicSchemeActionR8 GroupSchemeProductNormalizerR8 GroupSchemeFixedPointActionR8
variable (L : Type) [Field L] (J : Type) [Fintype J]
  (G : J → Grp (Over (Spec (CommRingCat.of L))))
  (a : ∀j,CategoryTheory.Aut (G j))

theorem pointProjection_automorphism (j : J) (x : base L ⟶ (∏ᶜ G).X) :
    pointProjection L J G j
      (pointAut L (FiniteProductAutomorphismActionR8.automorphism G a) x)=
    pointProjection L J G j x ≫ (a j).hom.hom.hom := by
  have hp := congrArg (fun f : (∏ᶜ G) ⟶ G j=>f.hom.hom)
    (FiniteProductAutomorphismActionR8.automorphism_projection G a j)
  change (FiniteProductAutomorphismActionR8.automorphism G a).hom.hom.hom ≫
    (Pi.π G j).hom.hom=(Pi.π G j).hom.hom ≫ (a j).hom.hom.hom at hp
  change (x ≫ (FiniteProductAutomorphismActionR8.automorphism G a).hom.hom.hom) ≫
    (Pi.π G j).hom.hom=(x ≫ (Pi.π G j).hom.hom) ≫ (a j).hom.hom.hom
  rw [Category.assoc,hp,←Category.assoc]

end Feit.GroupSchemeProductAutPointR10
