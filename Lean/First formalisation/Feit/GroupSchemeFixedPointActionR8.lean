import Feit.AlgebraicSchemeActionR8
import Feit.SkewFixedPoints

/-! The actual rational fixed-point action of commuting group-scheme
automorphisms. The inclusion, fixedness and covariance are constructed
from the original scheme maps, rather than supplied action premises. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeFixedPointActionR8
open AlgebraicSchemeActionR8
variable (k : Type) [Field k]
variable {G : Grp (Over (Spec (CommRingCat.of k)))}

def pointEnd (F : End G) : (base k ⟶ G.X) →* (base k ⟶ G.X) where
  toFun x := x ≫ F.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' x y := MonObj.mul_comp x y _

def pointAut (c : Aut G) : MulAut (base k ⟶ G.X) where
  toFun x := x ≫ c.hom.hom.hom
  invFun x := x ≫ c.inv.hom.hom
  left_inv x := by
    change (x ≫ c.hom.hom.hom) ≫ c.inv.hom.hom=x
    have h := congrArg (fun f : G ⟶ G=>f.hom.hom) c.hom_inv_id
    change c.hom.hom.hom ≫ c.inv.hom.hom=𝟙 G.X at h
    rw [Category.assoc,h,Category.comp_id]
  right_inv x := by
    change (x ≫ c.inv.hom.hom) ≫ c.hom.hom.hom=x
    have h := congrArg (fun f : G ⟶ G=>f.hom.hom) c.inv_hom_id
    change c.inv.hom.hom ≫ c.hom.hom.hom=𝟙 G.X at h
    rw [Category.assoc,h,Category.comp_id]
  map_mul' x y := MonObj.mul_comp x y _

variable {B : Type} [Group B] (c : B →* Aut G)

def pointAction : B →* MulAut (base k ⟶ G.X) where
  toFun b := pointAut k (c b)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change x ≫ (c 1).hom.hom.hom=x
    rw [map_one]
    exact Category.comp_id x
  map_mul' b d := by
    apply MulEquiv.ext
    intro x
    change x ≫ (c (b*d)).hom.hom.hom=
      (x ≫ (c d).hom.hom.hom) ≫ (c b).hom.hom.hom
    rw [map_mul]
    exact (Category.assoc _ _ _).symm

variable (F : End G) (hcF : ∀b,(c b).hom ≫ F=F ≫ (c b).hom)

include hcF in
theorem point_commutes (b : B) (x : base k ⟶ G.X) :
    pointEnd k F (pointAction k c b x)=pointAction k c b (pointEnd k F x) := by
  have h := congrArg (fun f : G ⟶ G=>x ≫ f.hom.hom) (hcF b)
  change x ≫ ((c b).hom.hom.hom ≫ F.hom.hom)=
    x ≫ (F.hom.hom ≫ (c b).hom.hom.hom) at h
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

abbrev fixedPoints := SkewFixedPoints.fixedSubgroup (pointEnd k F)

def fixedAction : B →* MulAut (fixedPoints k F) where
  toFun b :=
    { toFun := fun x=>⟨pointAction k c b x.val,by
        have hx : pointEnd k F x.val=x.val := x.property
        change pointEnd k F (pointAction k c b x.val)=pointAction k c b x.val
        rw [point_commutes k c F hcF,hx]⟩
      invFun := fun x=>⟨(pointAction k c b).symm x.val,by
        have hx : pointEnd k F x.val=x.val := x.property
        change pointEnd k F ((pointAction k c b).symm x.val)=(pointAction k c b).symm x.val
        apply (pointAction k c b).injective
        rw [←point_commutes k c F hcF,MulEquiv.apply_symm_apply,hx]⟩
      left_inv := fun x=>Subtype.ext ((pointAction k c b).symm_apply_apply x.val)
      right_inv := fun x=>Subtype.ext ((pointAction k c b).apply_symm_apply x.val)
      map_mul' := fun x y=>Subtype.ext ((pointAction k c b).map_mul x.val y.val) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : MulAut (base k ⟶ G.X)=>f x.val) (pointAction k c).map_one
  map_mul' b d := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : MulAut (base k ⟶ G.X)=>f x.val) ((pointAction k c).map_mul b d)

def inclusion : fixedPoints k F →* (base k ⟶ G.X) := (fixedPoints k F).subtype

theorem inclusion_fixed (n : fixedPoints k F) :
    inclusion k F n ≫ F.hom.hom=inclusion k F n := n.property

theorem inclusion_covariance (b : B) (n : fixedPoints k F) :
    inclusion k F n ≫ (c b).hom.hom.hom=inclusion k F (fixedAction k c F hcF b n) := rfl

end Feit.GroupSchemeFixedPointActionR8
