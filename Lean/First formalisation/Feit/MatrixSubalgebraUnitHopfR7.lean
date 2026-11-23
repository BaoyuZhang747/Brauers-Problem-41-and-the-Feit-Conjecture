import Feit.MatrixSubalgebraUnitCoordinateR7
import Feit.GeneralLinearDiagonalHopfR6

/-! The concrete matrix-subalgebra unit functor has its actual represented
group law and Hopf algebra. Its coordinate quotient to ambient GL preserves
comultiplication and counit. No representation or group-scheme premise. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped BigOperators TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixSubalgebraUnitHopfR7
open MatrixSubalgebraUnitCoordinateR7

universe u
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I]
  (B : Subalgebra F (Matrix I I F))

abbrev coordinateObject : (CommAlgCat.{u} F)ᵒᵖ :=
  op (CommAlgCat.of F (UnitRing F I B))

def points : ((CommAlgCat.{u} F)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (MatrixSubalgebraUnitFunctorR7.points F A.unop.unop I B)
  map f := MonCat.ofHom (MatrixSubalgebraUnitFunctorR7.pointsMap F _ I B _ f.unop.unop.hom)
  map_id A := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact MatrixSubalgebraUnitFunctorR7.pointsMap_id F A.unop.unop I B g
  map_comp f g := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact (MatrixSubalgebraUnitFunctorR7.pointsMap_comp F _ I B _ _
      f.unop.unop.hom g.unop.unop.hom x).symm

def represented : (points F I B ⋙ forget MonCat).RepresentableBy (coordinateObject F I B) where
  homEquiv {X} :=
    { toFun := fun f => toPoints F I B f.unop.hom
      invFun := fun g => (CommAlgCat.ofHom (fromPoints F I B g)).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply CommAlgCat.hom_ext
        exact fromPoints_toPoints F I B f.unop.hom
      right_inv := fun g => toPoints_fromPoints F I B g }
  homEquiv_comp f g := toPoints_comp F I B g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject F I B) :=
  MonObj.ofRepresentableBy (coordinateObject F I B) (points F I B) (represented F I B)

def pointMulEquiv (A : CommAlgCat.{u} F) :
    ((op A) ⟶ coordinateObject F I B) ≃* MatrixSubalgebraUnitFunctorR7.points F A I B :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject F I B) (points F I B)
    (represented F I B)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} F)
    (f : (op A) ⟶ coordinateObject F I B) :
    pointMulEquiv F I B A f = toPoints F I B f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject F I B) :=
  GrpObj.ofInvertible (coordinateObject F I B) (fun X f =>
    let e := pointMulEquiv F I B X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra F (UnitRing F I B) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat F).inverse.obj
    (op (Grp.mk (coordinateObject F I B)))).hopfAlgebra

theorem counit_eq : counitAlgHom F (UnitRing F I B)=
    fromPoints F I B (1 : MatrixSubalgebraUnitFunctorR7.points F F I B) := rfl

theorem comul_eq : comulAlgHom F (UnitRing F I B)=
    fromPoints F I B (A := UnitRing F I B ⊗[F] UnitRing F I B)
      (toPoints F I B (A := UnitRing F I B ⊗[F] UnitRing F I B) (Algebra.TensorProduct.includeLeft :
        UnitRing F I B →ₐ[F] UnitRing F I B ⊗[F] UnitRing F I B) *
       toPoints F I B (A := UnitRing F I B ⊗[F] UnitRing F I B) (Algebra.TensorProduct.includeRight :
        UnitRing F I B →ₐ[F] UnitRing F I B ⊗[F] UnitRing F I B)) := rfl

theorem quotientMap_counit :
    (counitAlgHom F (UnitRing F I B)).comp (quotientMap F I B)=
      counitAlgHom F (GeneralLinearCoordinateAlgebraR6.CoordinateRing F I) := by
  rw [counit_eq,fromPoints_comp,GeneralLinearDiagonalHopfR6.counit_eq]
  rfl

theorem toPoints_entry {A : Type u} [CommRing A] [Algebra F A]
    (f : UnitRing F I B →ₐ[F] A) (i j : I) :
    (toPoints F I B f).val i j=f (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j)) :=
  GeneralLinearCoordinateAlgebraR6.toMatrix_apply F I _ i j

theorem fromPoints_entry {A : Type u} [CommRing A] [Algebra F A]
    (g : MatrixSubalgebraUnitFunctorR7.points F A I B) (i j : I) :
    fromPoints F I B g (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j))=g.val i j := by
  change ((fromPoints F I B g).comp (quotientMap F I B)) _=_
  rw [fromPoints_comp,GeneralLinearCoordinateAlgebraR6.fromMatrix_entry]

set_option maxHeartbeats 800000 in
theorem comul_entry (i j : I) :
    comulAlgHom F (UnitRing F I B)
      (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j))=
      ∑ k,quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i k) ⊗ₜ[F]
        quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I k j) := by
  rw [comul_eq,fromPoints_entry]
  simp only [Subgroup.coe_mul,Units.val_mul,Matrix.mul_apply,
    toPoints_entry,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]

theorem quotientMap_comul :
    (Algebra.TensorProduct.map (quotientMap F I B) (quotientMap F I B)).comp
      (comulAlgHom F (GeneralLinearCoordinateAlgebraR6.CoordinateRing F I))=
        (comulAlgHom F (UnitRing F I B)).comp (quotientMap F I B) := by
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext F I
    (A := UnitRing F I B ⊗[F] UnitRing F I B)
  intro i j
  simp only [AlgHom.comp_apply,GeneralLinearDiagonalHopfR6.comul_entry,
    map_sum,Algebra.TensorProduct.map_tmul,comul_entry]

def quotientBialgHom : GeneralLinearCoordinateAlgebraR6.CoordinateRing F I →ₐc[F]
    UnitRing F I B :=
  .ofAlgHom (quotientMap F I B) (quotientMap_counit F I B) (quotientMap_comul F I B)

end Feit.MatrixSubalgebraUnitHopfR7
