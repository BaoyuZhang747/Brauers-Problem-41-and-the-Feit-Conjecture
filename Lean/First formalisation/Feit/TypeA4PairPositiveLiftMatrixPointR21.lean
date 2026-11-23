import Feit.TypeA4PairWordTorusConjugationR21
import Feit.TypeA4PairOrderFiveMatrixPointR21

/-! The literal positive-lift word conjugates the SAME original order-five
matrix point to its square. This uses the actual torus action and the
original point's pullback law, not an action-matching or unit-order premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveLiftMatrixPointR21
open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20
open TypeA4PairIntegralRootMatricesR21 TypeA4PairTorusMatricesR21
open TypeA4PairOrderFivePointR20 TypeA4PairOrderFiveMatrixPointR21
open TypeA4PairPositiveLiftUnitR21 TypeA4PairWordTorusConjugationR21

attribute [local instance] rootFintype

variable {k : Type*} [Field k] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem positiveLiftUnit_inv_matrixPoint :
    (positiveLiftUnit k)⁻¹ * matrixPoint hζ * positiveLiftUnit k = matrixPoint hζ ^ 2 := by
  have ht : (point hζ).comp gluedPositiveLift.toIntLinearEquiv.toLinearMap.toAddMonoidHom =
      point hζ + point hζ := by
    apply AddMonoidHom.ext
    intro x
    change point hζ (gluedPositiveLift x) = point hζ x + point hζ x
    exact (point_positiveLift hζ x).trans (two_nsmul (point hζ x))
  change (positiveLiftUnit k)⁻¹ * torusUnit k (point hζ) * positiveLiftUnit k =
    torusUnit k (point hζ) ^ 2
  rw [positiveLiftUnit_inv_torus_conjugation, ht, torusUnit_add, pow_two]

end Feit.TypeA4PairPositiveLiftMatrixPointR21
