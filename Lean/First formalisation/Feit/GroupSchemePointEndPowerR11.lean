import Feit.GroupSchemeFixedPointActionR8

/-! Actual rational-point endomorphisms preserve scheme powers. These are
group and category identities only; no Lang or finite-fixed input occurs. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemePointEndPowerR11
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

variable (k : Type) [Field k]
variable {G : Grp (Over (Spec (CommRingCat.of k)))}

def pointEndHom : End G →* Monoid.End (base k ⟶ G.X) where
  toFun := pointEnd k
  map_one' := by
    apply Monoid.End.ext
    intro x
    change x ≫ 𝟙 G.X = x
    exact Category.comp_id x
  map_mul' F Q := by
    apply Monoid.End.ext
    intro x
    change x ≫ (Q.hom.hom ≫ F.hom.hom) = (x ≫ Q.hom.hom) ≫ F.hom.hom
    exact (Category.assoc _ _ _).symm

theorem pointEnd_power (sigma : End G) (r : ℕ) :
    pointEndHom k (sigma ^ r) = (pointEndHom k sigma) ^ r :=
  map_pow (pointEndHom k) sigma r

theorem iterate_apply (sigma : End G) (r : ℕ) (x : base k ⟶ G.X) :
    (pointEnd k sigma)^[r] x = x ≫ (sigma ^ r).hom.hom :=
  (congrArg (fun f : Monoid.End (base k ⟶ G.X) => f x)
    (pointEnd_power k sigma r)).symm

end Feit.GroupSchemePointEndPowerR11
