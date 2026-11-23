import Feit.GeneralLinearDiagonalTupleEquivR12

/-! An actual morphism of full diagonal tori induces its literal map on
unit tuples over every coefficient algebra. No transition formula is an
extra premise: it is obtained using the proved coordinate equivalence. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.GeneralLinearDiagonalTupleMapR12
open IntegerWeightSchemeCocharacterR6 GeneralLinearDiagonalWordR12
open GeneralLinearDiagonalTuplePointR12 GeneralLinearDiagonalTupleEquivR12

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
variable (A : CommAlgCat.{0} K)
variable (f : diagonalGroup K I ⟶ diagonalGroup K I)

def tupleMap : (I → Aˣ) →* (I → Aˣ) where
  toFun t := (tupleEquiv K I A).symm (tuplePoint K I A t ≫ f.hom.hom)
  map_one' := by
    change (tupleEquiv K I A).symm (tuplePointHom K I A 1 ≫ f.hom.hom) = 1
    rw [map_one, MonObj.one_comp, map_one]
  map_mul' t u := by
    change (tupleEquiv K I A).symm (tuplePointHom K I A (t * u) ≫ f.hom.hom) = _
    rw [map_mul, MonObj.mul_comp, map_mul]
    rfl

theorem tuplePoint_tupleMap (t : I → Aˣ) :
    tuplePoint K I A (tupleMap K I A f t) = tuplePoint K I A t ≫ f.hom.hom :=
  (tupleEquiv K I A).apply_symm_apply _

theorem tupleMap_coordinates
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    tupleMap K I A f (pointCoordinates K I A x) =
      pointCoordinates K I A (x ≫ f.hom.hom) := by
  change (tupleEquiv K I A).symm
    (tuplePoint K I A (pointCoordinates K I A x) ≫ f.hom.hom) = _
  rw [tuplePoint_pointCoordinates]
  rfl

end Feit.GeneralLinearDiagonalTupleMapR12
