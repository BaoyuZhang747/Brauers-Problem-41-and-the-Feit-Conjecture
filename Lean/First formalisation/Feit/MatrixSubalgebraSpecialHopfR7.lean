import Feit.MatrixSubalgebraSpecialCoordinateR7
import Feit.MatrixSubalgebraUnitHopfR7

/-! Actual determinant-one matrix-algebra group structure, retaining the literal inclusion and every test-algebra point. No new mathematical input. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped BigOperators TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixSubalgebraSpecialHopfR7
open MatrixSubalgebraSpecialCoordinateR7 MatrixSubalgebraSpecialFunctorR7
open MatrixSubalgebraUnitCoordinateR7 MatrixSubalgebraSpecialFunctorR7

universe u
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I] (B : Subalgebra F (Matrix I I F))

local instance specialCommRing : CommRing (SpecialRing F I B) := inferInstance
local instance specialAlgebra : Algebra F (SpecialRing F I B) := inferInstance

abbrev coordinateObject : (CommAlgCat.{u} F)ᵒᵖ := op (CommAlgCat.of F (SpecialRing F I B))

def points : ((CommAlgCat.{u} F)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (specialPoints F I B A.unop.unop)
  map f := MonCat.ofHom (MatrixSubalgebraSpecialFunctorR7.map F I B _ _ f.unop.unop.hom)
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

set_option maxHeartbeats 800000 in
def represented : (points F I B ⋙ forget MonCat).RepresentableBy (coordinateObject F I B) where
  homEquiv {X} :=
    { toFun := fun f => toSpecial F I B f.unop.hom
      invFun := fun g => (CommAlgCat.ofHom (fromSpecial F I B g)).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply CommAlgCat.hom_ext
        exact fromSpecial_toSpecial F I B f.unop.hom
      right_inv := fun g => by
        change toSpecial F I B (A := X.unop)
          (fromSpecial F I B (A := X.unop) g)=g
        exact toSpecial_fromSpecial F I B (A := X.unop) g }
  homEquiv_comp f g := toSpecial_comp F I B g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject F I B) :=
  MonObj.ofRepresentableBy (coordinateObject F I B) (points F I B) (represented F I B)

def pointMulEquiv (A : CommAlgCat.{u} F) :
    (op A ⟶ coordinateObject F I B) ≃* specialPoints F I B A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject F I B) (points F I B)
    (represented F I B)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} F) (f : op A ⟶ coordinateObject F I B) :
    pointMulEquiv F I B A f=toSpecial F I B f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject F I B) :=
  GrpObj.ofInvertible (coordinateObject F I B) (fun X f =>
    let e := pointMulEquiv F I B X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra F (SpecialRing F I B) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat F).inverse.obj
    (op (Grp.mk (coordinateObject F I B)))).hopfAlgebra

theorem counit_eq : counitAlgHom F (SpecialRing F I B)=
    fromSpecial F I B (1 : specialPoints F I B F) := rfl

set_option maxHeartbeats 800000 in
theorem comul_eq : comulAlgHom F (SpecialRing F I B)=
    fromSpecial F I B (A := SpecialRing F I B ⊗[F] SpecialRing F I B)
      (toSpecial F I B (A := SpecialRing F I B ⊗[F] SpecialRing F I B)
        (Algebra.TensorProduct.includeLeft :
          SpecialRing F I B →ₐ[F] SpecialRing F I B ⊗[F] SpecialRing F I B) *
       toSpecial F I B (A := SpecialRing F I B ⊗[F] SpecialRing F I B)
        (Algebra.TensorProduct.includeRight :
          SpecialRing F I B →ₐ[F] SpecialRing F I B ⊗[F] SpecialRing F I B)) := rfl

theorem specialQuotient_counit :
    (counitAlgHom F (SpecialRing F I B)).comp (specialQuotient F I B)=
      counitAlgHom F (UnitRing F I B) := by
  rw [counit_eq,fromSpecial_comp,MatrixSubalgebraUnitHopfR7.counit_eq,map_one]

set_option maxHeartbeats 800000 in
theorem comul_entry (i j : I) :
    comulAlgHom F (SpecialRing F I B)
      (specialQuotient F I B (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j)))=
      ∑ k,specialQuotient F I B (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i k)) ⊗ₜ[F]
        specialQuotient F I B (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I k j)) := by
  rw [comul_eq,fromSpecial_entry]
  change ∑ k,(toSpecial F I B (Algebra.TensorProduct.includeLeft :
      SpecialRing F I B →ₐ[F] SpecialRing F I B ⊗[F] SpecialRing F I B)).val.val i k *
    (toSpecial F I B (Algebra.TensorProduct.includeRight :
      SpecialRing F I B →ₐ[F] SpecialRing F I B ⊗[F] SpecialRing F I B)).val.val k j=_
  simp only [toSpecial_entry,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]

theorem specialQuotient_comul :
    (Algebra.TensorProduct.map (specialQuotient F I B) (specialQuotient F I B)).comp
      (comulAlgHom F (UnitRing F I B))=
        (comulAlgHom F (SpecialRing F I B)).comp (specialQuotient F I B) := by
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext F I
    (A := SpecialRing F I B ⊗[F] SpecialRing F I B)
  intro i j
  change (Algebra.TensorProduct.map (specialQuotient F I B) (specialQuotient F I B))
    (comulAlgHom F (UnitRing F I B)
      (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j)))=
    comulAlgHom F (SpecialRing F I B)
      (specialQuotient F I B (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j)))
  simp only [MatrixSubalgebraUnitHopfR7.comul_entry,map_sum,
    Algebra.TensorProduct.map_tmul,comul_entry]

def specialQuotientBialgHom : UnitRing F I B →ₐc[F] SpecialRing F I B :=
  .ofAlgHom (specialQuotient F I B) (specialQuotient_counit F I B) (specialQuotient_comul F I B)

end Feit.MatrixSubalgebraSpecialHopfR7
