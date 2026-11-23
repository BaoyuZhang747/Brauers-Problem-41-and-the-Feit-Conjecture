import Feit.TypeA4PairNormalizerRootDichotomyR24
import Feit.TypeA4PairSimpleDoubleCosetR23

/-! The simple Bruhat multiplication alternative for every element of the
actual matrix normalizer. The uniform inverse-root dichotomy and the
existing local rank-one decomposition derive both cells. This remains on
the constructed matrix group; no original Carter identification is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairArbitraryNormalizerBruhatR24
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21
open TypeA4PairCorootTorusR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRankOneConjugationR21 TypeA4PairRankOneUnitCalculusR22
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairTorusWeylSubgroupR23
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairRootNegationTransportR24 TypeA4PairSimpleDoubleCosetR23
open TypeA4PairNormalizerRootDichotomyR24

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem simpleUnit_rootHom_nonzero_leftCell (i : Fin 8) (b : k) (hb : b ≠ 0) :
    ∃ c ∈ positiveB k, simpleUnit k i * rootHom k i (Multiplicative.ofAdd b) =
      c * oppositeRootHom k i (Multiplicative.ofAdd b⁻¹) := by
  let a : kˣ := Units.mk0 b hb
  have hd : rootHom k i (Multiplicative.ofAdd b) =
      oppositeRootHom k i (Multiplicative.ofAdd b⁻¹) * rankOneUnit k i a *
        oppositeRootHom k i (Multiplicative.ofAdd b⁻¹) := by
    simpa only [a, Units.val_mk0, Units.val_inv_eq_inv_val] using
      rootHom_unit_decomposition k i a
  have hNY : simpleUnit k i * oppositeRootHom k i (Multiplicative.ofAdd b⁻¹) =
      rootHom k i (Multiplicative.ofAdd (-b⁻¹)) * simpleUnit k i := by
    have h := simpleUnit_inv_rootHom_conjugation k i (-b⁻¹)
    rw [neg_neg] at h
    rw [← h]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hH : corootUnit k (basisRoot i) a ∈ matrixTorus k :=
    ⟨Multiplicative.ofAdd (corootPoint k (basisRoot i) a), rfl⟩
  have hNH : simpleUnit k i * corootUnit k (basisRoot i) a *
      (simpleUnit k i)⁻¹ ∈ positiveB k :=
    (show matrixTorus k ≤ positiveB k from le_sup_left)
      ((Subgroup.mem_normalizer_iff.mp (simpleUnit_mem_normalizer_matrixTorus k i) _).mp hH)
  have hsq : simpleUnit k i ^ 2 ∈ positiveB k := by
    rw [simpleUnit_sq_coroot]
    exact corootUnit_mem_positiveB k i (-1)
  have hX : rootHom k i (Multiplicative.ofAdd (-b⁻¹)) ∈ positiveB k :=
    (show positiveGenerated k ≤ positiveB k from le_sup_right)
      (root_mem_positiveGenerated k i (-b⁻¹))
  let c := rootHom k i (Multiplicative.ofAdd (-b⁻¹)) *
    (simpleUnit k i * corootUnit k (basisRoot i) a * (simpleUnit k i)⁻¹) *
      simpleUnit k i ^ 2
  refine ⟨c, (positiveB k).mul_mem ((positiveB k).mul_mem hX hNH) hsq, ?_⟩
  rw [hd]
  calc
    _ = (simpleUnit k i * oppositeRootHom k i (Multiplicative.ofAdd b⁻¹)) *
        rankOneUnit k i a * oppositeRootHom k i (Multiplicative.ofAdd b⁻¹) := by
      simp only [mul_assoc]
    _ = (rootHom k i (Multiplicative.ofAdd (-b⁻¹)) * simpleUnit k i) *
        (corootUnit k (basisRoot i) a * simpleUnit k i) *
          oppositeRootHom k i (Multiplicative.ofAdd b⁻¹) := by
      rw [hNY, rankOneUnit_eq_coroot_mul]
    _ = _ := by
      dsimp only [c]
      simp only [pow_two, mul_assoc, inv_mul_cancel_left]

theorem simpleUnit_positiveB_normalizer (i : Fin 8) (n : (Matrix Index Index k)ˣ)
    (hn : n ∈ matrixN k) (b : (Matrix Index Index k)ˣ) (hb : b ∈ positiveB k) :
    (∃ x ∈ positiveB k, ∃ y ∈ positiveB k,
      simpleUnit k i * b * n = x * (simpleUnit k i * n) * y) ∨
    (∃ x ∈ positiveB k, ∃ y ∈ positiveB k,
      simpleUnit k i * b * n = x * n * y) := by
  obtain ⟨v, hv, s, he⟩ := simpleUnit_positiveB_conjugation_factor k i b hb
  have hcomm : simpleUnit k i * rootHom k i (Multiplicative.ofAdd (-s)) =
      oppositeRootHom k i (Multiplicative.ofAdd s) * simpleUnit k i := by
    simpa only [neg_neg] using simpleUnit_rootHom_commutation k i (-s)
  have hbase : simpleUnit k i * b =
      v * (simpleUnit k i * rootHom k i (Multiplicative.ofAdd (-s))) := by
    calc
      _ = (simpleUnit k i * b * (simpleUnit k i)⁻¹) * simpleUnit k i := by simp
      _ = v * (oppositeRootHom k i (Multiplicative.ofAdd s) * simpleUnit k i) := by
        rw [he, mul_assoc]
      _ = _ := by rw [← hcomm]
  rcases inverse_root_parameter_dichotomy k n hn i with hX | hY
  · refine Or.inl ⟨v, hv, n⁻¹ * rootHom k i (Multiplicative.ofAdd (-s)) * n,
      (show positiveGenerated k ≤ positiveB k from le_sup_right) (hX (-s)), ?_⟩
    rw [hbase]
    simp only [mul_assoc, mul_inv_cancel_left]
  · by_cases hs : -s = 0
    · refine Or.inl ⟨v, hv, 1, (positiveB k).one_mem, ?_⟩
      rw [hbase, hs, ofAdd_zero, map_one]
      simp only [mul_one, mul_assoc]
    · obtain ⟨c, hc, hec⟩ := simpleUnit_rootHom_nonzero_leftCell k i (-s) hs
      refine Or.inr ⟨v * c, (positiveB k).mul_mem hv hc,
        n⁻¹ * oppositeRootHom k i (Multiplicative.ofAdd ((-s)⁻¹)) * n,
        (show positiveGenerated k ≤ positiveB k from le_sup_right) (hY ((-s)⁻¹)), ?_⟩
      rw [hbase, hec]
      simp only [mul_assoc, mul_inv_cancel_left]

end Feit.TypeA4PairArbitraryNormalizerBruhatR24
