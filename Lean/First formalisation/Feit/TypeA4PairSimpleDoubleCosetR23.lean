import Feit.TypeA4PairPositiveSimpleDecompositionR23
import Feit.TypeA4PairPositiveTorusSubgroupR23
import Feit.TypeA4PairRankOneUnitCalculusR22

/-! The local two-double-coset rule for the original simple Weyl unit.
Actual positive factorization and rank-one unit identities derive the
zero/nonzero alternatives over a field. No global Bruhat rule is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSimpleDoubleCosetR23
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21
open TypeA4PairCorootTorusR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRankOneUnitCalculusR22 TypeA4PairRankOneConjugationR21
open TypeA4PairWeylTorusConjugationR21 TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairPositiveSimpleDecompositionR23

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem corootUnit_mem_positiveB (i : Fin 8) (a : kˣ) :
    corootUnit k (basisRoot i) a ∈ positiveB k := by
  apply (show matrixTorus k ≤ positiveB k from le_sup_left)
  exact ⟨Multiplicative.ofAdd (corootPoint k (basisRoot i) a), rfl⟩

theorem oppositeRootHom_nonzero_doubleCoset (i : Fin 8) (t : k) (ht : t ≠ 0) :
    ∃ x ∈ positiveB k, ∃ y ∈ positiveB k,
      oppositeRootHom k i (Multiplicative.ofAdd t) = x * simpleUnit k i * y := by
  let a : kˣ := (Units.mk0 t ht)⁻¹
  have ha : (a⁻¹).val = t := by simp [a]
  have hX : rootHom k i (Multiplicative.ofAdd a.val) ∈ positiveB k :=
    (show positiveGenerated k ≤ positiveB k from le_sup_right)
      (root_mem_positiveGenerated k i a.val)
  have he : oppositeRootHom k i (Multiplicative.ofAdd t) =
      rootHom k i (Multiplicative.ofAdd a.val) * (rankOneUnit k i a)⁻¹ *
        rootHom k i (Multiplicative.ofAdd a.val) := by
    simpa only [ha] using oppositeRootHom_unit_decomposition k i a
  rw [← rankOneUnit_neg k i a, rankOneUnit_eq_coroot_mul k i (-a)] at he
  refine ⟨rootHom k i (Multiplicative.ofAdd a.val) * corootUnit k (basisRoot i) (-a),
    (positiveB k).mul_mem hX (corootUnit_mem_positiveB k i (-a)),
    rootHom k i (Multiplicative.ofAdd a.val), hX, ?_⟩
  simpa only [mul_assoc] using he

theorem simpleUnit_positiveB_conjugation_factor (i : Fin 8)
    (b : (Matrix Index Index k)ˣ) (hb : b ∈ positiveB k) :
    ∃ v ∈ positiveB k, ∃ s : k,
      simpleUnit k i * b * (simpleUnit k i)⁻¹ =
        v * oppositeRootHom k i (Multiplicative.ofAdd s) := by
  obtain ⟨a, ha, u, hu, rfl⟩ := (mem_positiveB_iff k b).mp hb
  obtain ⟨c, hc, s, rfl⟩ := exists_factorization k i u hu
  let C : MulAut (Matrix Index Index k)ˣ := MulAut.conj (simpleUnit k i)
  have haC : C a ∈ positiveB k := by
    apply (show matrixTorus k ≤ positiveB k from le_sup_left)
    rcases ha with ⟨z, rfl⟩
    change simpleUnit k i * torusUnit k z.toAdd * (simpleUnit k i)⁻¹ ∈ matrixTorus k
    rw [simpleUnit_torus_conjugation]
    exact ⟨Multiplicative.ofAdd _, rfl⟩
  have hcC : C c ∈ positiveGenerated k :=
    simpleUnit_positiveConjugateGenerated_map_le k i
      (Subgroup.mem_map.mpr ⟨c, hc, rfl⟩)
  have hX : C (rootHom k i (Multiplicative.ofAdd s)) =
      oppositeRootHom k i (Multiplicative.ofAdd (-s)) :=
    simpleUnit_rootHom_conjugation k i s
  refine ⟨C a * C c, (positiveB k).mul_mem haC
    ((show positiveGenerated k ≤ positiveB k from le_sup_right) hcC), -s, ?_⟩
  change C (a * (c * rootHom k i (Multiplicative.ofAdd s))) = _
  simp only [map_mul, hX, mul_assoc]

theorem simpleUnit_positiveB_simpleUnit (i : Fin 8)
    (b : (Matrix Index Index k)ˣ) (hb : b ∈ positiveB k) :
    simpleUnit k i * b * simpleUnit k i ∈ positiveB k ∨
      ∃ x ∈ positiveB k, ∃ y ∈ positiveB k,
        simpleUnit k i * b * simpleUnit k i = x * simpleUnit k i * y := by
  obtain ⟨v, hv, s, he⟩ := simpleUnit_positiveB_conjugation_factor k i b hb
  have hsq : simpleUnit k i ^ 2 ∈ positiveB k := by
    rw [simpleUnit_sq_coroot]
    exact corootUnit_mem_positiveB k i (-1)
  have hprod : simpleUnit k i * b * simpleUnit k i =
      (v * oppositeRootHom k i (Multiplicative.ofAdd s)) * simpleUnit k i ^ 2 := by
    rw [← he]
    simp only [pow_two, mul_assoc, inv_mul_cancel_left]
  by_cases hs : s = 0
  · left
    rw [hprod, hs, ofAdd_zero, map_one, mul_one]
    exact (positiveB k).mul_mem hv hsq
  · obtain ⟨x, hx, y, hy, heY⟩ := oppositeRootHom_nonzero_doubleCoset k i s hs
    refine Or.inr ⟨v * x, (positiveB k).mul_mem hv hx,
      y * simpleUnit k i ^ 2, (positiveB k).mul_mem hy hsq, ?_⟩
    rw [hprod, heY]
    simp only [mul_assoc]

end Feit.TypeA4PairSimpleDoubleCosetR23
