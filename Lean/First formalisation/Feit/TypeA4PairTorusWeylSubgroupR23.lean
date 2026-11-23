import Feit.TypeA4PairPositiveTorusSubgroupR23
import Feit.TypeA4PairRankOneConjugationR21

/-! The literal torus and simple Weyl units generate a subgroup in which the
torus is normal. Together with the original positive Borel subgroup it
generates the original root-generated matrix group. No Weyl quotient or
Bruhat relation is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusWeylSubgroupR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairTorusMatricesR21 TypeA4PairWeylTorusConjugationR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRankOneConjugationR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveTorusSubgroupR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def simpleWeylGenerated : Subgroup (Matrix Index Index k)ˣ :=
  Subgroup.closure (Set.range (simpleUnit k))

def matrixN : Subgroup (Matrix Index Index k)ˣ :=
  matrixTorus k ⊔ simpleWeylGenerated k

theorem simpleUnit_mem_simpleWeylGenerated (i : Fin 8) :
    simpleUnit k i ∈ simpleWeylGenerated k :=
  Subgroup.subset_closure ⟨i, rfl⟩

theorem matrixTorus_le_matrixN : matrixTorus k ≤ matrixN k := le_sup_left

theorem simpleUnit_mem_matrixN (i : Fin 8) : simpleUnit k i ∈ matrixN k :=
  (show simpleWeylGenerated k ≤ matrixN k from le_sup_right)
    (simpleUnit_mem_simpleWeylGenerated k i)

theorem simpleUnit_mem_normalizer_matrixTorus (i : Fin 8) :
    simpleUnit k i ∈ Subgroup.normalizer (matrixTorus k : Set (Matrix Index Index k)ˣ) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · rintro ⟨t, rfl⟩
    change simpleUnit k i * torusUnit k t.toAdd * (simpleUnit k i)⁻¹ ∈ matrixTorus k
    rw [simpleUnit_torus_conjugation]
    exact ⟨Multiplicative.ofAdd _, rfl⟩
  · intro hx
    have hback : (simpleUnit k i)⁻¹ *
        (simpleUnit k i * x * (simpleUnit k i)⁻¹) * simpleUnit k i ∈ matrixTorus k := by
      obtain ⟨t, ht⟩ := hx
      rw [← ht]
      change (simpleUnit k i)⁻¹ * torusUnit k t.toAdd * simpleUnit k i ∈ matrixTorus k
      rw [simpleUnit_inv_torus_conjugation]
      exact ⟨Multiplicative.ofAdd _, rfl⟩
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hback

theorem simpleWeylGenerated_le_normalizer_matrixTorus :
    simpleWeylGenerated k ≤
      Subgroup.normalizer (matrixTorus k : Set (Matrix Index Index k)ˣ) := by
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨i, rfl⟩
  exact simpleUnit_mem_normalizer_matrixTorus k i

theorem matrixN_le_normalizer_matrixTorus :
    matrixN k ≤ Subgroup.normalizer (matrixTorus k : Set (Matrix Index Index k)ˣ) :=
  sup_le (matrixTorus k).le_normalizer (simpleWeylGenerated_le_normalizer_matrixTorus k)

theorem matrixTorus_normal_in_matrixN : ((matrixTorus k).subgroupOf (matrixN k)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (matrixTorus_le_matrixN k)).mpr
    (matrixN_le_normalizer_matrixTorus k)

theorem simpleWeylGenerated_le_rootGenerated : simpleWeylGenerated k ≤ rootGenerated k := by
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨i, rfl⟩
  rw [← rankOneUnit_one]
  exact rankOneUnit_mem k i 1

theorem matrixN_le_rootGenerated : matrixN k ≤ rootGenerated k :=
  sup_le ((show matrixTorus k ≤ positiveB k from le_sup_left).trans
      (positiveB_le_rootGenerated k))
    (simpleWeylGenerated_le_rootGenerated k)

theorem rootGenerated_eq_positiveB_sup_matrixN :
    rootGenerated k = positiveB k ⊔ matrixN k := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    change x ∈ positiveB k ⊔ matrixN k
    have hp : positiveGenerated k ≤ positiveB k ⊔ matrixN k :=
      (show positiveGenerated k ≤ positiveB k from le_sup_right).trans le_sup_left
    rcases hx with ⟨⟨i, s⟩, rfl⟩ | ⟨⟨i, s⟩, rfl⟩
    · exact hp (root_mem_positiveGenerated k i s)
    · have hn : simpleUnit k i ∈ positiveB k ⊔ matrixN k :=
        (show matrixN k ≤ positiveB k ⊔ matrixN k from le_sup_right)
          (simpleUnit_mem_matrixN k i)
      have hx : rootHom k i (Multiplicative.ofAdd (-s)) ∈ positiveB k ⊔ matrixN k :=
        hp (root_mem_positiveGenerated k i (-s))
      have hm := (positiveB k ⊔ matrixN k).mul_mem
        ((positiveB k ⊔ matrixN k).mul_mem hn hx)
        ((positiveB k ⊔ matrixN k).inv_mem hn)
      simpa only [simpleUnit_rootHom_conjugation, neg_neg] using hm
  · exact sup_le (positiveB_le_rootGenerated k) (matrixN_le_rootGenerated k)

end Feit.TypeA4PairTorusWeylSubgroupR23
