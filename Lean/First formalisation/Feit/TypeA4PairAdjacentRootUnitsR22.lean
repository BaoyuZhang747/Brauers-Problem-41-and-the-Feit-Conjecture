import Feit.TypeA4PairAdjacentWeylParametersR22

/-! The adjacent root parameter is packaged using the already proved literal
polynomial, and the remaining divided-column zero needed by the two-parameter
Chevalley product is proved on the original carrier. No relation is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentRootUnitsR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairRankOneStringsR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairRootColumnsR21
open TypeA4PairSimpleRootGeometryR22 TypeA4PairMixedRootColumnsR22
open TypeA4PairSignedWeylActionR21 TypeA4PairAdjacentRootColumnsR22
open TypeA4PairAdjacentWeylParametersR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem adjacent_raising_raising_dividedSquare_zero (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    raisingK k i * raisingK k j * dividedSquareK k i = 0 := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hp : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot j) (basisRoot i)).val = 1 := by
    rw [pairing_reflected, root_pairing_self, hji, hc]
    norm_num
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rcases a with l | s
  · change (raisingK k i).mulVecLin ((raisingK k j).mulVecLin
      ((dividedSquareK k i).mulVecLin (cartanVector k l))) = 0
    rw [dividedSquare_cartan, map_zero, map_zero]
  · change (raisingK k i).mulVecLin ((raisingK k j).mulVecLin
      ((dividedSquareK k i).mulVecLin (rootVector k s))) = 0
    by_cases hs : s = negative (basisRoot i)
    · subst s
      rw [dividedSquare_negative, raising_root_reflection k j _ hji]
      exact raising_zero_of_pairings k i _ (by omega) (by omega)
    · rw [dividedSquare_root_zero k i s hs, map_zero, map_zero]

def adjacentRootHom (i j : Fin 8) : Multiplicative k →* (Matrix Index Index k)ˣ :=
  (MulAut.conj (simpleUnit k i)).toMonoidHom.comp (rootHom k j)

theorem adjacentRootHom_eq_conjugate (i j : Fin 8) (t : k) :
    adjacentRootHom k i j (Multiplicative.ofAdd t) =
      simpleUnit k i * rootHom k j (Multiplicative.ofAdd t) * (simpleUnit k i)⁻¹ := rfl

theorem adjacentRootHom_injective (i j : Fin 8) :
    Function.Injective (adjacentRootHom k i j) :=
  (MulAut.conj (simpleUnit k i)).injective.comp (rootHom_injective k j)

theorem adjacentRootHom_val (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    (adjacentRootHom k i j (Multiplicative.ofAdd t)).val =
      1 + t • (raisingK k i * raisingK k j - raisingK k j * raisingK k i) -
        t ^ 2 • (raisingK k i * dividedSquareK k j * raisingK k i) := by
  change (simpleUnit k i).val * (rootHom k j (Multiplicative.ofAdd t)).val *
    (simpleUnit k i).inv = _
  exact simpleUnit_conjugates_rootHom_adjacent k i j hij hc t

theorem adjacentRootHom_value (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    (adjacentRootHom k i j (Multiplicative.ofAdd t)).val =
      DividedQuadraticRootUnitsR21.value
        (raisingK k i * raisingK k j - raisingK k j * raisingK k i)
        (-(raisingK k i * dividedSquareK k j * raisingK k i)) t := by
  rw [adjacentRootHom_val k i j hij hc]
  simp only [DividedQuadraticRootUnitsR21.value, smul_neg, sub_eq_add_neg]

end Feit.TypeA4PairAdjacentRootUnitsR22
