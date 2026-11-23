import Feit.GeneralLinearCoordinateAlgebraR6
import Feit.ImportedAlgebraCategoryCommHopfAlgCatR6

/-! Actual invertible matrices form a representable group functor. The checked
natural coordinate equivalence transfers the group law to the determinant
localization and hence to its genuine commutative Hopf-algebra structure. -/

noncomputable section
open CategoryTheory Opposite
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearRepresentableHopfR6
open GeneralLinearCoordinateAlgebraR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]

abbrev coordinateObject : (CommAlgCat.{u} K)ᵒᵖ :=
  op (CommAlgCat.of K (CoordinateRing K I))

/-- The values and maps are literal matrix GL groups and entrywise ring maps. -/
def points : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (Matrix.GeneralLinearGroup I A.unop.unop)
  map f := MonCat.ofHom (Matrix.GeneralLinearGroup.map f.unop.unop.hom.toRingHom)
  map_id A := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    rfl
  map_comp f g := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro x
    rfl

def represented : (points K I ⋙ forget MonCat).RepresentableBy (coordinateObject K I) where
  homEquiv {X} :=
    { toFun := fun f => toMatrix K I f.unop.hom
      invFun := fun g => (CommAlgCat.ofHom (fromMatrix K I g)).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply CommAlgCat.hom_ext
        exact fromMatrix_toMatrix K I f.unop.hom
      right_inv := fun g => toMatrix_fromMatrix K I g }
  homEquiv_comp f g := toMatrix_comp K I g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject K I) :=
  MonObj.ofRepresentableBy (coordinateObject K I) (points K I) (represented K I)

/-- This multiplicative equivalence retains the literal universal matrix
coordinate map, rather than merely a bijection of unrelated carriers. -/
def pointMulEquiv (A : CommAlgCat.{u} K) :
    ((op A) ⟶ coordinateObject K I) ≃* Matrix.GeneralLinearGroup I A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject K I) (points K I)
    (represented K I)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} K)
    (f : (op A) ⟶ coordinateObject K I) :
    pointMulEquiv K I A f = toMatrix K I f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject K I) :=
  GrpObj.ofInvertible (coordinateObject K I) (fun X f =>
    let e := pointMulEquiv K I X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra K (CoordinateRing K I) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat K).inverse.obj
    (op (Grp.mk (coordinateObject K I)))).hopfAlgebra

end Feit.GeneralLinearRepresentableHopfR6
