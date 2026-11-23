import Feit.GeneralLinearDiagonalWordPointsR12
import Feit.TypeAFramedReferenceTorusR9
import Feit.TypeAReferenceTorusReturnR9

/-! The represented full diagonal-torus word has the literal polynomial GL
word as its composite with the actual diagonal embedding, on every base
algebra. This uses the existing all-ring diagonal matrix calculation. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalWordSquareR12
open IntegerWeightSchemeCocharacterR6 GeneralLinearDiagonalSchemeR6
open GeneralLinearDiagonalWordR12 GeneralLinearDiagonalWordPointsR12
open ClassicalConcreteTorusBaseChangeR8

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]

theorem diagonal_point (A : CommAlgCat.{0} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A
      (x ≫ (diagonalEmbedding K I).hom.hom) =
        diagonalUnit A I (pointCoordinates K I A x) := by
  apply Units.ext
  exact diagonalEmbedding_point K I A x

theorem word_point_matrix (p : ℕ) [Fact p.Prime] [CharP K p]
    (k : ℕ) (b : Bool) (e : Equiv.Perm I) (A : CommAlgCat.{0} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A
      (x ≫ (word K I e (SignedPrimeTorusDenominatorR8.signedPrimePower p k b)).hom.hom ≫
        (diagonalEmbedding K I).hom.hom) =
      TypeATorusForwardConjugationR8.matrixWord K I p k b e A
        (GeneralLinearAffineGroupR6.pointEquiv K I A
          (x ≫ (diagonalEmbedding K I).hom.hom)) := by
  rw [← Category.assoc, diagonal_point, diagonal_point,
    TypeAFramedReferenceTorusR9.matrixWord_diagonal]
  apply congrArg (diagonalUnit A I)
  funext i
  rw [word_point]
  exact (congrFun (TypeAReferenceTorusReturnR9.polynomial_tupleAction K I p A k b e
    (pointCoordinates K I A x)) i).symm

end Feit.GeneralLinearDiagonalWordSquareR12
