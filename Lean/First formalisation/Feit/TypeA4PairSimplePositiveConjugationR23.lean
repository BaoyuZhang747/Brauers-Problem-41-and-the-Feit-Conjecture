import Feit.TypeA4PairPositiveGeneratedHeightR23
import Feit.TypeA4PairAdjacentChevalleyProductR22
import Feit.TypeA4PairDistinctRootCommutationR22

/-! A simple Weyl unit sends every other positive simple-root subgroup into
the original positive-generated subgroup. The adjacent case is the actual
Chevalley commutator and the orthogonal case uses actual parameter
commutation. No global Bruhat decomposition is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSimplePositiveConjugationR23
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairSimpleRootGeometryR22 TypeA4PairOrthogonalRootParametersR22
open TypeA4PairDistinctRootCommutationR22 TypeA4PairAdjacentRootUnitsR22
open TypeA4PairAdjacentChevalleyProductR22 TypeA4PairPositiveGeneratedHeightR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem adjacentRootHom_mem_positive (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    adjacentRootHom k i j (Multiplicative.ofAdd s) ∈ positiveGenerated k := by
  have hx := root_mem_positiveGenerated k i s
  have hy := root_mem_positiveGenerated k j 1
  have h := (positiveGenerated k).mul_mem
    ((positiveGenerated k).mul_mem ((positiveGenerated k).mul_mem hx hy)
      ((positiveGenerated k).inv_mem hx)) ((positiveGenerated k).inv_mem hy)
  simpa only [adjacent_rootHom_commutator k i j hij hc s 1, mul_one] using h

theorem simpleUnit_rootHom_conjugation_orthogonal (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) (s : k) :
    simpleUnit k i * rootHom k j (Multiplicative.ofAdd s) * (simpleUnit k i)⁻¹ =
      rootHom k j (Multiplicative.ofAdd s) := by
  have hx : Commute (rootHom k i (Multiplicative.ofAdd 1))
      (rootHom k j (Multiplicative.ofAdd s)) :=
    orthogonal_rootHom_commutation k i j hij hc 1 s
  have hy : Commute (oppositeRootHom k i (Multiplicative.ofAdd (-1)))
      (rootHom k j (Multiplicative.ofAdd s)) :=
    (rootHom_oppositeRootHom_commutation k j i hij.symm s (-1)).symm
  have hn : Commute (simpleUnit k i) (rootHom k j (Multiplicative.ofAdd s)) :=
    (hx.mul_left hy).mul_left hx
  rw [hn.eq, mul_inv_cancel_right]

theorem simpleUnit_other_positive_mem (i j : Fin 8) (hij : i ≠ j) (s : k) :
    simpleUnit k i * rootHom k j (Multiplicative.ofAdd s) * (simpleUnit k i)⁻¹ ∈
      positiveGenerated k := by
  rcases simple_pairing_cases i j hij with hc | hc
  · rw [simpleUnit_rootHom_conjugation_orthogonal k i j hij hc]
    exact root_mem_positiveGenerated k j s
  · rw [← adjacentRootHom_eq_conjugate]
    exact adjacentRootHom_mem_positive k i j hij hc s

def positiveExcept (i : Fin 8) : Subgroup (Matrix Index Index k)ˣ :=
  Subgroup.closure (Set.range (fun jt : {j : Fin 8 // i ≠ j} × k =>
    rootHom k jt.1.val (Multiplicative.ofAdd jt.2)))

theorem positiveExcept_le_positive (i : Fin 8) :
    positiveExcept k i ≤ positiveGenerated k := by
  apply (Subgroup.closure_le _).mpr
  rintro u ⟨⟨⟨j, hij⟩, s⟩, rfl⟩
  exact root_mem_positiveGenerated k j s

theorem simpleUnit_positiveExcept_map_le (i : Fin 8) :
    (positiveExcept k i).map (MulAut.conj (simpleUnit k i)) ≤ positiveGenerated k := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro u ⟨⟨⟨j, hij⟩, s⟩, rfl⟩
  change simpleUnit k i * rootHom k j (Multiplicative.ofAdd s) *
    (simpleUnit k i)⁻¹ ∈ positiveGenerated k
  exact simpleUnit_other_positive_mem k i j hij s

end Feit.TypeA4PairSimplePositiveConjugationR23
