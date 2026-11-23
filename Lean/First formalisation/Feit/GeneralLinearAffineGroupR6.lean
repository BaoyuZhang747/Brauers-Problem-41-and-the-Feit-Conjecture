import Feit.GeneralLinearRepresentableHopfR6
import Feit.ImportedAlgebraicGeometryGroupAffineR6

/-! The affine group scheme represented by the actual determinant-localized
coordinate algebra. Its points over every commutative base algebra are literal
invertible matrices, with the exact coordinate map and natural base change. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearAffineGroupR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearRepresentableHopfR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]

abbrev generalLinearGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (op (CommHopfAlgCat.of K (CoordinateRing K I)))

def pointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (generalLinearGroup K I).X) ≃*
      Matrix.GeneralLinearGroup I A :=
  letI : (algSpec (CommRingCat.of K)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).homMulEquiv
    (X := op A) (M := coordinateObject K I)).symm.trans
    (pointMulEquiv K I A)

def coordinatePullback (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (generalLinearGroup K I).X) :
    CoordinateRing K I →ₐ[K] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (generalLinearGroup K I).X) :
    pointEquiv K I A f = toMatrix K I (coordinatePullback K I A f) := rfl

theorem pointEquiv_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (generalLinearGroup K I).X)
    (i j : I) :
    pointEquiv K I A f i j = coordinatePullback K I A f (entry K I i j) := by
  rw [pointEquiv_apply,toMatrix_apply]

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} K)
    (g : Matrix.GeneralLinearGroup I A) :
    ((pointEquiv K I A).symm g).left =
      Spec.map (CommRingCat.ofHom (fromMatrix K I g).toRingHom) := rfl

set_option maxHeartbeats 800000 in
theorem coordinatePullback_symm (A : CommAlgCat.{u} K)
    (g : Matrix.GeneralLinearGroup I A) :
    coordinatePullback K I A ((pointEquiv K I A).symm g)=fromMatrix K I g := by
  change ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
    ((algSpec (CommRingCat.of K)).map
      (CommAlgCat.ofHom (fromMatrix K I g)).op)).unop.hom = _
  rw [Functor.FullyFaithful.preimage_map]
  rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (generalLinearGroup K I).X)
    (g : A ⟶ B) :
    coordinatePullback K I B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback K I A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (generalLinearGroup K I).X)
    (g : A ⟶ B) :
    pointEquiv K I B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      Matrix.GeneralLinearGroup.map g.hom.toRingHom (pointEquiv K I A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toMatrix_comp,pointEquiv_apply]

theorem pointEquiv_mul (A : CommAlgCat.{u} K)
    (f g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (generalLinearGroup K I).X) :
    pointEquiv K I A (f*g)=pointEquiv K I A f*pointEquiv K I A g :=
  (pointEquiv K I A).map_mul f g

end Feit.GeneralLinearAffineGroupR6
