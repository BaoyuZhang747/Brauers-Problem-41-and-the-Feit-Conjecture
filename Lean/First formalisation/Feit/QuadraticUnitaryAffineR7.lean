import Feit.QuadraticUnitaryHopfR7
import Feit.ImportedAlgebraicGeometryGroupAffineR6

/-! The genuine quadratic unitary F-functor is the point functor of an
explicit affine F-group scheme. The matrix coordinates and all-algebra
naturality are retained. The same-e splitting is expressed on all L-algebra
points; no Levi recognition or rational descent premise is introduced. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitaryAffineR7
open QuadraticUnitaryCoordinateR7 QuadraticUnitaryHopfR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

abbrev group : Grp (Over (Spec (CommRingCat.of F))) :=
  (hopfSpec (CommRingCat.of F)).obj
    (op (CommHopfAlgCat.of F (CoordinateRing I F K hquad)))

def pointEquiv (A : CommAlgCat.{u} F) :
    ((algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) ≃*
      QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A :=
  letI : (algSpec (CommRingCat.of F)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).homMulEquiv
    (X := op A) (M := coordinateObject I F K hquad)).symm.trans
    (pointMulEquiv I F K hquad A)

def coordinatePullback (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) :
    CoordinateRing I F K hquad →ₐ[F] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) :
    pointEquiv I F K hquad A f = toPoints I F K hquad (coordinatePullback I F K hquad A f) := rfl

theorem pointEquiv_matrix (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) :
    (pointEquiv I F K hquad A f).val.val =
      QuadraticMatrixCoordinateR7.toMatrix I F K hquad
        ((coordinatePullback I F K hquad A f).comp (quotientMap I F K hquad)) := rfl

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} F)
    (g : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A) :
    ((pointEquiv I F K hquad A).symm g).left =
      Spec.map (CommRingCat.ofHom (fromPoints I F K hquad g).toRingHom) := rfl

set_option maxHeartbeats 800000 in
theorem coordinatePullback_symm (A : CommAlgCat.{u} F)
    (g : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A) :
    coordinatePullback I F K hquad A ((pointEquiv I F K hquad A).symm g) =
      fromPoints I F K hquad g := by
  change ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage
    ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (fromPoints I F K hquad g)).op)).unop.hom = _
  rw [Functor.FullyFaithful.preimage_map]
  rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X)
    (g : A ⟶ B) :
    coordinatePullback I F K hquad B ((algSpec (CommRingCat.of F)).map g.op ≫ f) =
      g.hom.comp (coordinatePullback I F K hquad A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X)
    (g : A ⟶ B) :
    pointEquiv I F K hquad B ((algSpec (CommRingCat.of F)).map g.op ≫ f) =
      QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B g.hom
        (pointEquiv I F K hquad A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toPoints_comp,pointEquiv_apply]

theorem pointEquiv_mul (A : CommAlgCat.{u} F)
    (f g : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) :
    pointEquiv I F K hquad A (f*g) =
      pointEquiv I F K hquad A f * pointEquiv I F K hquad A g :=
  (pointEquiv I F K hquad A).map_mul f g

variable (L : Type u) [Field L] [Algebra F L] (e : K →ₐ[F] L)

local instance restrictedAlgebra (A : CommAlgCat.{u} L) : Algebra F A :=
  Algebra.compHom A (algebraMap F L)
local instance restrictedTower (A : CommAlgCat.{u} L) : IsScalarTower F L A :=
  .of_algebraMap_eq' rfl

set_option maxHeartbeats 800000 in
/-- All L-algebra points of the actual F-group, through the SAME embedding. -/
def splitPointEquiv (A : CommAlgCat.{u} L) :
    ((algSpec (CommRingCat.of F)).obj
      (op ((QuadraticUnitaryFunctorR7.scalarRestriction F L).obj A)) ⟶
        (group I F K hquad).X) ≃* Matrix.GeneralLinearGroup I A :=
  (pointEquiv I F K hquad ((QuadraticUnitaryFunctorR7.scalarRestriction F L).obj A)).trans
    (QuadraticSplitUnitaryCoordinatesR7.equiv I F K hquad L e A)

set_option maxHeartbeats 800000 in
theorem splitPointEquiv_comp (A B : CommAlgCat.{u} L)
    (f : (algSpec (CommRingCat.of F)).obj
      (op ((QuadraticUnitaryFunctorR7.scalarRestriction F L).obj A)) ⟶
        (group I F K hquad).X) (g : A ⟶ B) :
    splitPointEquiv I F K hquad L e B
      ((algSpec (CommRingCat.of F)).map
        ((QuadraticUnitaryFunctorR7.scalarRestriction F L).map g).op ≫ f) =
      Matrix.GeneralLinearGroup.map g.hom.toRingHom
        (splitPointEquiv I F K hquad L e A f) := by
  have hp := pointEquiv_comp I F K hquad
    ((QuadraticUnitaryFunctorR7.scalarRestriction F L).obj A)
    ((QuadraticUnitaryFunctorR7.scalarRestriction F L).obj B)
    f ((QuadraticUnitaryFunctorR7.scalarRestriction F L).map g)
  have he := congrArg (QuadraticSplitUnitaryCoordinatesR7.equiv I F K hquad L e B) hp
  exact he.trans (QuadraticSplitUnitaryCoordinatesR7.equiv_natural I F K hquad L e A B g.hom _)

end Feit.QuadraticUnitaryAffineR7
