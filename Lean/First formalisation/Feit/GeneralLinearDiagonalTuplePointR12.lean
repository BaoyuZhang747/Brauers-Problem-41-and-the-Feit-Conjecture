import Feit.GeneralLinearDiagonalWordSquareR12
import Feit.GeneralLinearDiagonalClosedImmersionR12
import Feit.TypeAProjectiveDiagonalEmbeddingR8

/-! Literal unit tuples give actual points of the represented full diagonal
torus. Their map is multiplicative and injective, and its composite with
the represented GL diagonal embedding is the original diagonal matrix.
All formulas hold over every commutative base algebra. -/
noncomputable section
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalTuplePointR12
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6
open GeneralLinearDiagonalSchemeR6 GeneralLinearDiagonalWordR12
open TypeADiagonalTorusRepresentationR8

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
variable (A : CommAlgCat.{0} K)

def latticePoint (t : I → Aˣ) : (I → ℤ) →+ Additive Aˣ where
  toFun a := Additive.ofMul (∏ i, t i ^ a i)
  map_zero' := by simp
  map_add' a b := by
    change (∏ i, t i ^ (a i + b i)) = (∏ i, t i ^ a i) * (∏ i, t i ^ b i)
    simp only [zpow_add, Finset.prod_mul_distrib]

def tuplePoint (t : I → Aˣ) :
    (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X :=
  (algSpec (CommRingCat.of K)).map
    (CommAlgCat.ofHom ((groupAlgebraPoints K A (I → ℤ)).symm
      (latticePoint K I A t))).op

theorem tuplePoint_coordinates (t : I → Aˣ) :
    pointCoordinates K I A (tuplePoint K I A t) = t := by
  funext i
  unfold pointCoordinates tuplePoint
  rw [Functor.FullyFaithful.preimage_map]
  have h := congrArg (fun f : (I → ℤ) →+ Additive Aˣ =>
    Additive.toMul (f (basisExponent I i)))
      ((groupAlgebraPoints K A (I → ℤ)).apply_symm_apply (latticePoint K I A t))
  simpa [coordinates, latticePoint, basisExponent, Pi.single_apply] using h

theorem tuplePoint_diagonal (t : I → Aˣ) :
    GeneralLinearAffineGroupR6.pointEquiv K I A
      (tuplePoint K I A t ≫ (diagonalEmbedding K I).hom.hom) =
        ClassicalConcreteTorusBaseChangeR8.diagonalUnit A I t := by
  rw [GeneralLinearDiagonalWordSquareR12.diagonal_point, tuplePoint_coordinates]

theorem diagonal_point_injective : Function.Injective (fun x :
    (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X =>
      GeneralLinearAffineGroupR6.pointEquiv K I A
        (x ≫ (diagonalEmbedding K I).hom.hom)) := by
  letI := GeneralLinearDiagonalClosedImmersionR12.diagonalEmbedding_isClosedImmersion K I
  letI : Mono (diagonalEmbedding K I).hom.hom :=
    Over.mono_of_mono_left (diagonalEmbedding K I).hom.hom
  intro x y h
  exact (cancel_mono (diagonalEmbedding K I).hom.hom).mp
    ((GeneralLinearAffineGroupR6.pointEquiv K I A).injective h)

theorem tuplePoint_injective : Function.Injective (tuplePoint K I A) := by
  intro t u h
  have hc := congrArg (pointCoordinates K I A) h
  simpa only [tuplePoint_coordinates] using hc

def tuplePointHom : (I → Aˣ) →*
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) where
  toFun := tuplePoint K I A
  map_one' := by
    apply diagonal_point_injective K I A
    dsimp only
    rw [tuplePoint_diagonal, MonObj.one_comp, map_one]
    apply Units.ext
    exact Matrix.diagonal_one
  map_mul' t u := by
    apply diagonal_point_injective K I A
    dsimp only
    rw [tuplePoint_diagonal, MonObj.mul_comp, map_mul,
      tuplePoint_diagonal, tuplePoint_diagonal]
    apply Units.ext
    change Matrix.diagonal (fun i => ((t i * u i : Aˣ) : A)) =
      Matrix.diagonal (fun i => (t i : A)) * Matrix.diagonal (fun i => (u i : A))
    rw [Matrix.diagonal_mul_diagonal]
    rfl

end Feit.GeneralLinearDiagonalTuplePointR12
