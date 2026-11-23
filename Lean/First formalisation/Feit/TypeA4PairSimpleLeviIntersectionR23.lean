import Feit.TypeA4PairSimpleLeviProductR23
import Feit.TypeA4PairPositiveBNontrivialR23

/-! The original local Levi factor meets U in exactly the original Xi range.
The actual two rank-one cells and forbidden opposite-root entry yield this
intersection, then K_i separation gives unique local product coordinates. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSimpleLeviIntersectionR23
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21 TypeA4PairCorootTorusR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveTorusSubgroupR23 TypeA4PairPositiveSimpleDecompositionR23
open TypeA4PairPositiveFactorIntersectionR23 TypeA4PairRankOneUnitCalculusR22
open TypeA4PairRankOneGeneratedCellsR22 TypeA4PairPositiveBNontrivialR23
open TypeA4PairSimpleParabolicR23 TypeA4PairSimpleLeviProductR23

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem rankOne_mem_positiveB_iff (i : Fin 8) (g : (Matrix Index Index k)ˣ)
    (hg : g ∈ rankOneGenerated k i) :
    g ∈ positiveB k ↔ ∃ (a : kˣ) (s : k),
      g = corootUnit k (basisRoot i) a * rootHom k i (Multiplicative.ofAdd s) := by
  constructor
  · intro hb
    rcases hasCell_of_mem k i g hg with ⟨t, a, s, rfl⟩ | ⟨a, s, rfl⟩
    · have hh : corootUnit k (basisRoot i) a ∈ positiveB k :=
        (show matrixTorus k ≤ positiveB k from le_sup_left)
          ⟨Multiplicative.ofAdd (corootPoint k (basisRoot i) a), rfl⟩
      have hx : rootHom k i (Multiplicative.ofAdd s) ∈ positiveB k :=
        (show positiveGenerated k ≤ positiveB k from le_sup_right)
          (root_mem_positiveGenerated k i s)
      have hy : oppositeRootHom k i (Multiplicative.ofAdd t) ∈ positiveB k := by
        have h := (positiveB k).mul_mem
          ((positiveB k).mul_mem hb ((positiveB k).inv_mem hx)) ((positiveB k).inv_mem hh)
        simpa only [mul_inv_cancel_right] using h
      have ht := (oppositeRootHom_mem_positiveB_iff k i t).mp hy
      refine ⟨a, s, ?_⟩
      rw [ht, ofAdd_zero, map_one, one_mul]
    · have hh : corootUnit k (basisRoot i) a ∈ positiveB k :=
        (show matrixTorus k ≤ positiveB k from le_sup_left)
          ⟨Multiplicative.ofAdd (corootPoint k (basisRoot i) a), rfl⟩
      have hx : rootHom k i (Multiplicative.ofAdd s) ∈ positiveB k :=
        (show positiveGenerated k ≤ positiveB k from le_sup_right)
          (root_mem_positiveGenerated k i s)
      have hn : simpleUnit k i ∈ positiveB k := by
        have h := (positiveB k).mul_mem ((positiveB k).inv_mem hh)
          ((positiveB k).mul_mem hb ((positiveB k).inv_mem hx))
        simpa only [mul_inv_cancel_right, rankOneUnit_eq_coroot_mul,
          inv_mul_cancel_left] using h
      exact False.elim (simpleUnit_not_mem_normalizer_positiveB k i
        ((positiveB k).le_normalizer hn))
  · rintro ⟨a, s, rfl⟩
    exact (positiveB k).mul_mem
      ((show matrixTorus k ≤ positiveB k from le_sup_left)
        ⟨Multiplicative.ofAdd (corootPoint k (basisRoot i) a), rfl⟩)
      ((show positiveGenerated k ≤ positiveB k from le_sup_right)
        (root_mem_positiveGenerated k i s))

theorem mem_levi_positive_iff (i : Fin 8) (g : (Matrix Index Index k)ˣ) :
    g ∈ simpleLevi k i ∧ g ∈ positiveGenerated k ↔ g ∈ (rootHom k i).range := by
  constructor
  · rintro ⟨hl, hu⟩
    obtain ⟨t, ht, r, hr, rfl⟩ := (mem_simpleLevi_iff k i g).mp hl
    have htB : t ∈ positiveB k := (show matrixTorus k ≤ positiveB k from le_sup_left) ht
    have hrB : r ∈ positiveB k := by
      have h := (positiveB k).mul_mem ((positiveB k).inv_mem htB)
        ((show positiveGenerated k ≤ positiveB k from le_sup_right) hu)
      simpa only [inv_mul_cancel_left] using h
    obtain ⟨a, s, rfl⟩ := (rankOne_mem_positiveB_iff k i r hr).mp hrB
    have htH : t * corootUnit k (basisRoot i) a ∈ matrixTorus k :=
      (matrixTorus k).mul_mem ht ⟨Multiplicative.ofAdd (corootPoint k (basisRoot i) a), rfl⟩
    have htHU : t * corootUnit k (basisRoot i) a ∈ positiveGenerated k := by
      have h := (positiveGenerated k).mul_mem hu
        ((positiveGenerated k).inv_mem (root_mem_positiveGenerated k i s))
      simpa only [← mul_assoc, mul_inv_cancel_right] using h
    have htH1 : t * corootUnit k (basisRoot i) a = 1 :=
      (Subgroup.disjoint_def.mp (matrixTorus_disjoint_positive k)) htH htHU
    refine ⟨Multiplicative.ofAdd s, ?_⟩
    rw [← mul_assoc, htH1, one_mul]
  · rintro ⟨a, rfl⟩
    exact ⟨(show rankOneGenerated k i ≤ simpleLevi k i from le_sup_right)
      (root_mem k i a.toAdd), root_mem_positiveGenerated k i a.toAdd⟩

theorem levi_positive_intersection (i : Fin 8) :
    simpleLevi k i ⊓ positiveGenerated k = (rootHom k i).range := by
  ext g
  exact mem_levi_positive_iff k i g

theorem factor_levi_disjoint (i : Fin 8) :
    Disjoint (positiveConjugateGenerated k i) (simpleLevi k i) := by
  apply Subgroup.disjoint_def.mpr
  intro g hk hl
  have hr := (mem_levi_positive_iff k i g).mp
    ⟨hl, positiveConjugateGenerated_le_positive k i hk⟩
  exact (Subgroup.disjoint_def.mp (positive_factor_root_disjoint k i)) hk hr

theorem existsUnique_levi_factorization (i : Fin 8) (g : (Matrix Index Index k)ˣ)
    (hg : g ∈ simpleParabolic k i) :
    ∃! z : positiveConjugateGenerated k i × simpleLevi k i, g = z.1.val * z.2.val := by
  obtain ⟨c, hc, l, hl, he⟩ := (mem_simpleParabolic_factor_iff k i g).mp hg
  refine ⟨(⟨c, hc⟩, ⟨l, hl⟩), he.symm, ?_⟩
  intro z hz
  apply Subgroup.mul_injective_of_disjoint (factor_levi_disjoint k i)
  exact hz.symm.trans he.symm

end Feit.TypeA4PairSimpleLeviIntersectionR23
