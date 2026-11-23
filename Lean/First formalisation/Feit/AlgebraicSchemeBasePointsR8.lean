import Feit.AlgebraicSchemeActionR8
import Feit.ImportedAlgebraicGeometryGroupAffineR6

/-! The actual identity base and its affine-algebra presentation have a
canonical isomorphism whose underlying scheme map is the identity.
Precomposition transports group-valued points without changing matrices. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.AlgebraicSchemeBasePointsR8
open AlgebraicSchemeActionR8
universe u
variable (k : Type u) [Field k]

def baseIso : base k ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) :=
  Over.isoMk (Iso.refl _) (by
    change (𝟙 _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _
    simp)

theorem baseIso_hom_left : (baseIso k).hom.left=𝟙 (Spec (CommRingCat.of k)) := rfl

def pointEquiv (G : Grp (Over (Spec (CommRingCat.of k)))) :
    (((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) ⟶ G.X) ≃*
      (base k ⟶ G.X) where
  toFun x := (baseIso k).hom ≫ x
  invFun x := (baseIso k).inv ≫ x
  left_inv x := by
    change (baseIso k).inv ≫ ((baseIso k).hom ≫ x) = x
    rw [←Category.assoc,(baseIso k).inv_hom_id,Category.id_comp]
  right_inv x := by
    change (baseIso k).hom ≫ ((baseIso k).inv ≫ x) = x
    rw [←Category.assoc,(baseIso k).hom_inv_id,Category.id_comp]
  map_mul' x y := MonObj.comp_mul _ x y

theorem pointEquiv_natural {G H : Grp (Over (Spec (CommRingCat.of k)))}
    (f : G ⟶ H)
    (x : ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) ⟶ G.X) :
    pointEquiv k H (x ≫ f.hom.hom)=pointEquiv k G x ≫ f.hom.hom := by
  change (baseIso k).hom ≫ (x ≫ f.hom.hom)=((baseIso k).hom ≫ x) ≫ f.hom.hom
  exact (Category.assoc _ _ _).symm

theorem pointEquiv_left (G : Grp (Over (Spec (CommRingCat.of k))))
    (x : ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) ⟶ G.X) :
    (pointEquiv k G x).left=x.left := by
  change (𝟙 _) ≫ x.left=x.left
  exact Category.id_comp _
end Feit.AlgebraicSchemeBasePointsR8
