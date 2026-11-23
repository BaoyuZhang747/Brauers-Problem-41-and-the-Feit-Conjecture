import Feit.GroupSchemeFixedPointActionR8

/-! Fixed point transport for an actual group scheme automorphism square.
The group scheme remains abstract throughout this construction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductConjugateFixedR10
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

section General
variable (L : Type) [Field L] {G : Grp (Over (Spec (CommRingCat.of L)))}
  (e : CategoryTheory.Aut G) (F Q : End G) (he : e.hom ≫ Q=F ≫ e.hom)

include he in
theorem point_square (x : base L ⟶ (G).X) :
    pointEnd L Q (pointAut L e x)=pointAut L e (pointEnd L F x) := by
  have h := congrArg (fun f=>f.hom.hom) he
  change e.hom.hom.hom ≫ Q.hom.hom=F.hom.hom ≫ e.hom.hom.hom at h
  change (x ≫ e.hom.hom.hom) ≫ Q.hom.hom=(x ≫ F.hom.hom) ≫ e.hom.hom.hom
  rw [Category.assoc,h,←Category.assoc]

def schemeFixedEquiv : fixedPoints L F ≃* fixedPoints L Q where
  toFun x := ⟨pointAut L e x.val,by
    change pointEnd L Q (pointAut L e x.val)=pointAut L e x.val
    rw [point_square L e F Q he]
    exact congrArg (pointAut L e) x.property⟩
  invFun x := ⟨(pointAut L e).symm x.val,by
    change pointEnd L F ((pointAut L e).symm x.val)=(pointAut L e).symm x.val
    apply (pointAut L e).injective
    rw [←point_square L e F Q he,MulEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((pointAut L e).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((pointAut L e).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext ((pointAut L e).map_mul x.val y.val)
theorem schemeFixedEquiv_value (x : fixedPoints L F) :
    (schemeFixedEquiv L e F Q he x).val=pointAut L e x.val := rfl
end General

end Feit.TypeAProductConjugateFixedR10
