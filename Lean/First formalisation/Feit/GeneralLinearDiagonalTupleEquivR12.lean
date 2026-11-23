import Feit.GeneralLinearDiagonalTuplePointR12

/-! The literal tuple parametrization exhausts all points of the represented
full diagonal torus over every coefficient algebra. This supplies the exact
coordinate inverse needed to restrict an actual torus transition. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.GeneralLinearDiagonalTupleEquivR12
open IntegerWeightSchemeCocharacterR6 GeneralLinearDiagonalWordR12
open GeneralLinearDiagonalTuplePointR12

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
variable (A : CommAlgCat.{0} K)

theorem tuplePoint_pointCoordinates
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    tuplePoint K I A (pointCoordinates K I A x) = x := by
  apply diagonal_point_injective K I A
  dsimp only
  rw [tuplePoint_diagonal, GeneralLinearDiagonalWordSquareR12.diagonal_point]

def tupleEquiv : (I → Aˣ) ≃*
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) where
  toFun := tuplePoint K I A
  invFun := pointCoordinates K I A
  left_inv := tuplePoint_coordinates K I A
  right_inv := tuplePoint_pointCoordinates K I A
  map_mul' := (tuplePointHom K I A).map_mul

end Feit.GeneralLinearDiagonalTupleEquivR12
