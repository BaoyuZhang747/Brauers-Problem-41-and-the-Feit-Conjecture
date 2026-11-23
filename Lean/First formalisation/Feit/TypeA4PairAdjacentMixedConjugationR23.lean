import Feit.TypeA4PairAdjacentChevalleyProductR22
import Feit.TypeA4PairRankOneConjugationR21

/-! The opposite simple parameter conjugates the actual adjacent parameter
with the derived plus t*s coefficient. The proof uses the original coroot
square and Chevalley product, with no division or normalization premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentMixedConjugationR23
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairCorootTorusR21 TypeA4PairRankOneConjugationR21
open TypeA4PairAdjacentRootUnitsR22 TypeA4PairAdjacentChevalleyProductR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem simpleUnit_sq_rootHom_adjacent (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    simpleUnit k i ^ 2 * rootHom k j (Multiplicative.ofAdd s) *
        (simpleUnit k i ^ 2)⁻¹ = rootHom k j (Multiplicative.ofAdd (-s)) := by
  have hv : (corootPoint k (basisRoot i) (-1) (basisRoot j).val).toMul.val = -1 := by
    rw [corootPoint_negOne_root_value, hc]
    norm_num
  rw [simpleUnit_sq_coroot]
  change torusUnit k (corootPoint k (basisRoot i) (-1)) *
      rootHom k j (Multiplicative.ofAdd s) *
        (torusUnit k (corootPoint k (basisRoot i) (-1)))⁻¹ = _
  rw [torus_rootHom_conjugation, hv, neg_one_mul]

theorem simpleUnit_adjacentRootHom_conjugation (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    simpleUnit k i * adjacentRootHom k i j (Multiplicative.ofAdd s) *
        (simpleUnit k i)⁻¹ = rootHom k j (Multiplicative.ofAdd (-s)) := by
  rw [adjacentRootHom_eq_conjugate]
  calc
    simpleUnit k i *
        (simpleUnit k i * rootHom k j (Multiplicative.ofAdd s) * (simpleUnit k i)⁻¹) *
          (simpleUnit k i)⁻¹ =
      simpleUnit k i ^ 2 * rootHom k j (Multiplicative.ofAdd s) *
        (simpleUnit k i ^ 2)⁻¹ := by
          simp only [pow_two, mul_inv_rev, mul_assoc]
    _ = _ := simpleUnit_sq_rootHom_adjacent k i j hc s

theorem rootHom_conjugation_adjacent (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t s : k) :
    rootHom k i (Multiplicative.ofAdd t) * rootHom k j (Multiplicative.ofAdd s) *
        (rootHom k i (Multiplicative.ofAdd t))⁻¹ =
      adjacentRootHom k i j (Multiplicative.ofAdd (t * s)) *
        rootHom k j (Multiplicative.ofAdd s) := by
  rw [adjacent_rootHom_product k i j hij hc, mul_inv_cancel_right]

theorem oppositeRootHom_adjacentRootHom_conjugation (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t s : k) :
    oppositeRootHom k i (Multiplicative.ofAdd t) *
        adjacentRootHom k i j (Multiplicative.ofAdd s) *
          (oppositeRootHom k i (Multiplicative.ofAdd t))⁻¹ =
      rootHom k j (Multiplicative.ofAdd (t * s)) *
        adjacentRootHom k i j (Multiplicative.ofAdd s) := by
  let C : MulAut (Matrix Index Index k)ˣ := MulAut.conj (simpleUnit k i)
  have hX : C (rootHom k i (Multiplicative.ofAdd (-t))) =
      oppositeRootHom k i (Multiplicative.ofAdd t) := by
    change simpleUnit k i * rootHom k i (Multiplicative.ofAdd (-t)) *
      (simpleUnit k i)⁻¹ = _
    simpa only [neg_neg] using simpleUnit_rootHom_conjugation k i (-t)
  have hJ : C (rootHom k j (Multiplicative.ofAdd s)) =
      adjacentRootHom k i j (Multiplicative.ofAdd s) := rfl
  have hG (u : k) : C (adjacentRootHom k i j (Multiplicative.ofAdd u)) =
      rootHom k j (Multiplicative.ofAdd (-u)) :=
    simpleUnit_adjacentRootHom_conjugation k i j hc u
  have h := congrArg C (rootHom_conjugation_adjacent k i j hij hc (-t) s)
  simpa only [map_mul, map_inv, hX, hJ, hG, neg_mul, neg_neg] using h

theorem oppositeRootHom_adjacentRootHom_negative (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t s : k) :
    oppositeRootHom k i (Multiplicative.ofAdd t) *
        adjacentRootHom k i j (Multiplicative.ofAdd s) *
          oppositeRootHom k i (Multiplicative.ofAdd (-t)) =
      rootHom k j (Multiplicative.ofAdd (t * s)) *
        adjacentRootHom k i j (Multiplicative.ofAdd s) := by
  simpa only [ofAdd_neg, map_inv] using
    oppositeRootHom_adjacentRootHom_conjugation k i j hij hc t s

end Feit.TypeA4PairAdjacentMixedConjugationR23
