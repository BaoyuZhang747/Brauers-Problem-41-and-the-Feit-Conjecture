import Feit.TypeA4PairAdjacentRootUnitsR22
import Feit.TypeA4PairOrthogonalRootParametersR22
import Feit.AdjacentDividedQuadraticProductR22

/-! The two-parameter adjacent Chevalley product on the original matrices.
Every polynomial hypothesis is derived from actual columns and divided
relations. The gamma parameter has the fixed literal polynomial and sign. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentChevalleyProductR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairAdjacentDividedSerreR22 TypeA4PairOrthogonalRootParametersR22
open TypeA4PairAdjacentRootUnitsR22 DividedQuadraticRootUnitsR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem adjacent_rootHom_product (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s t : k) :
    rootHom k i (Multiplicative.ofAdd s) * rootHom k j (Multiplicative.ofAdd t) =
      adjacentRootHom k i j (Multiplicative.ofAdd (s * t)) *
        rootHom k j (Multiplicative.ofAdd t) * rootHom k i (Multiplicative.ofAdd s) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  apply Units.ext
  change (rootHom k i (Multiplicative.ofAdd s)).val *
      (rootHom k j (Multiplicative.ofAdd t)).val =
    (adjacentRootHom k i j (Multiplicative.ofAdd (s * t))).val *
      (rootHom k j (Multiplicative.ofAdd t)).val *
        (rootHom k i (Multiplicative.ofAdd s)).val
  rw [adjacentRootHom_value k i j hij hc]
  change value (raisingK k i) (dividedSquareK k i) s *
      value (raisingK k j) (dividedSquareK k j) t = _
  exact AdjacentDividedQuadraticProductR22.value_mul_value
    (raisingK k i) (raisingK k j) (dividedSquareK k i) (dividedSquareK k j)
    (raisingK_square k i) (raisingK_square k j)
    (raisingK_dividedSquareK k i) (raisingK_dividedSquareK k j)
    (distinct_dividedSquare_mul_zero k i j hij)
    (distinct_dividedSquare_mul_zero k j i hij.symm)
    (adjacent_divided_serre k i j hij hc) (adjacent_divided_serre k j i hij.symm hji)
    (adjacent_raising_raising_dividedSquare_zero k i j hc)
    (adjacent_raising_raising_dividedSquare_zero k j i hji) s t

theorem adjacent_rootHom_commutator (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s t : k) :
    rootHom k i (Multiplicative.ofAdd s) * rootHom k j (Multiplicative.ofAdd t) *
        (rootHom k i (Multiplicative.ofAdd s))⁻¹ *
        (rootHom k j (Multiplicative.ofAdd t))⁻¹ =
      adjacentRootHom k i j (Multiplicative.ofAdd (s * t)) := by
  rw [adjacent_rootHom_product k i j hij hc, mul_inv_cancel_right, mul_inv_cancel_right]

end Feit.TypeA4PairAdjacentChevalleyProductR22
