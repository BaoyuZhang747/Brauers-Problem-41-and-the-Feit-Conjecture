import Feit.QuadraticUnitaryCoordinateR7
import Feit.GeneralLinearRepresentableHopfR6

/-! The actual quadratic F-unitary functor is represented by its explicit
Gram-coordinate quotient, and its genuine group law supplies the Hopf
structure. No representability, descent, or Levi premise is used. -/

noncomputable section
open CategoryTheory Opposite
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitaryHopfR7
open QuadraticUnitaryCoordinateR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

abbrev coordinateObject : (CommAlgCat.{u} F)ᵒᵖ :=
  op (CommAlgCat.of F (CoordinateRing I F K hquad))

def points : ((CommAlgCat.{u} F)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A.unop.unop)
  map f := MonCat.ofHom (((QuadraticUnitaryFunctorR7.points I F K hquad).map f.unop.unop).hom)
  map_id A := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact ConcreteCategory.congr_hom
      ((QuadraticUnitaryFunctorR7.points I F K hquad).map_id A.unop.unop) g
  map_comp f g := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact ConcreteCategory.congr_hom
      ((QuadraticUnitaryFunctorR7.points I F K hquad).map_comp f.unop.unop g.unop.unop) x

/-- Representability by the constructed F-algebra, with the literal Gram points. -/
def represented : (points I F K hquad ⋙ forget MonCat).RepresentableBy
    (coordinateObject I F K hquad) where
  homEquiv {X} :=
    { toFun := fun f => toPoints I F K hquad f.unop.hom
      invFun := fun g => (CommAlgCat.ofHom (fromPoints I F K hquad g)).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply CommAlgCat.hom_ext
        exact fromPoints_toPoints I F K hquad f.unop.hom
      right_inv := fun g => toPoints_fromPoints I F K hquad g }
  homEquiv_comp f g := toPoints_comp I F K hquad g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject I F K hquad) :=
  MonObj.ofRepresentableBy (coordinateObject I F K hquad) (points I F K hquad)
    (represented I F K hquad)

def pointMulEquiv (A : CommAlgCat.{u} F) :
    ((op A) ⟶ coordinateObject I F K hquad) ≃*
      QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject I F K hquad) (points I F K hquad)
    (represented I F K hquad)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} F)
    (f : (op A) ⟶ coordinateObject I F K hquad) :
    pointMulEquiv I F K hquad A f = toPoints I F K hquad f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject I F K hquad) :=
  GrpObj.ofInvertible (coordinateObject I F K hquad) (fun X f =>
    let e := pointMulEquiv I F K hquad X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra F (CoordinateRing I F K hquad) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat F).inverse.obj
    (op (Grp.mk (coordinateObject I F K hquad)))).hopfAlgebra

end Feit.QuadraticUnitaryHopfR7
