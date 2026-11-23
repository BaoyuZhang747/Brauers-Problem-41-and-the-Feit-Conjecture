import Feit.SchemeGroupTranslationsR8

/-! Literal naturality of two-sided translations under actual group-scheme
maps, including polynomial Frobenius maps that need not be isomorphisms. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeTranslationNaturalityR8
open AlgebraicSchemeActionR8 SchemeGroupTranslationsR8
universe u
variable (k : Type u) [Field k]
variable {G G' : Grp (Over (Spec (CommRingCat.of k)))}

theorem natural (F : G ⟶ G') (a b : base k ⟶ G.X) :
    translate k G a b ≫ F.hom.hom =
      F.hom.hom ≫ translate k G' (a ≫ F.hom.hom) (b ≫ F.hom.hom) := by
  rw [translate_point]
  simp only [translate,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,Category.id_comp]

theorem fixed (F : G ⟶ G) (a b : base k ⟶ G.X)
    (ha : a ≫ F.hom.hom = a) (hb : b ≫ F.hom.hom = b) :
    translate k G a b ≫ F.hom.hom = F.hom.hom ≫ translate k G a b := by
  simpa only [ha,hb] using natural k F a b

end Feit.GroupSchemeTranslationNaturalityR8
