import Feit.TypeA4PairPositiveGeneratedHeightR23
import Feit.TypeA4PairTorusRootConjugationR21
import Feit.TypeA4PairQuarterTurnTorusInversionR22
import Feit.TypeA4PairTorusGenerationR21

/-! The existing faithful matrix torus normalizes the literal positive-simple
generated subgroup, intersects it trivially, and forms an actual product
subgroup with it. No global Bruhat decomposition or Carter identification
is part of this local construction. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairGlueLatticeR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairPositiveRootHeightR23 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairTorusGenerationR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem matrixTorus_le_normalizer_positive :
    matrixTorus k ≤ Subgroup.normalizer (positiveGenerated k : Set (Matrix Index Index k)ˣ) := by
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro t ⟨a, rfl⟩ x ⟨⟨i, s⟩, rfl⟩
  change torusUnit k a.toAdd * rootHom k i (Multiplicative.ofAdd s) *
    (torusUnit k a.toAdd)⁻¹ ∈ positiveGenerated k
  rw [torus_rootHom_conjugation]
  exact root_mem_positiveGenerated k i _

theorem torusUnit_eq_one_of_mem_positive (t : glued →+ Additive kˣ)
    (ht : torusUnit k t ∈ positiveGenerated k) : torusUnit k t = 1 := by
  apply Units.ext
  ext a b
  by_cases hab : a = b
  · subst b
    exact hasPositiveHeight_of_mem k (torusUnit k t) ht a a le_rfl
  · change Matrix.diagonal (fun c => (weight k t c).val) a b =
      (1 : Matrix Index Index k) a b
    rw [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

theorem torusUnit_mem_positive_iff (t : glued →+ Additive kˣ) :
    torusUnit k t ∈ positiveGenerated k ↔ t = 0 := by
  constructor
  · intro ht
    apply torusUnit_injective k
    exact (torusUnit_eq_one_of_mem_positive k t ht).trans (torusUnit_zero k).symm
  · rintro rfl
    rw [torusUnit_zero]
    exact (positiveGenerated k).one_mem

theorem matrixTorus_disjoint_positive :
    Disjoint (matrixTorus k) (positiveGenerated k) := by
  apply Subgroup.disjoint_def.mpr
  rintro x ⟨t, rfl⟩ hx
  exact torusUnit_eq_one_of_mem_positive k t.toAdd hx

def positiveB : Subgroup (Matrix Index Index k)ˣ :=
  matrixTorus k ⊔ positiveGenerated k

theorem positiveB_carrier :
    (positiveB k : Set (Matrix Index Index k)ˣ) =
      (matrixTorus k : Set (Matrix Index Index k)ˣ) *
        (positiveGenerated k : Set (Matrix Index Index k)ˣ) :=
  Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (matrixTorus_le_normalizer_positive k)

theorem mem_positiveB_iff (x : (Matrix Index Index k)ˣ) :
    x ∈ positiveB k ↔ ∃ t ∈ matrixTorus k, ∃ u ∈ positiveGenerated k, t * u = x := by
  change x ∈ (positiveB k : Set (Matrix Index Index k)ˣ) ↔ _
  rw [positiveB_carrier, Set.mem_mul]
  rfl

theorem positive_normal_in_positiveB :
    ((positiveGenerated k).subgroupOf (positiveB k)).Normal :=
  Subgroup.normal_subgroupOf_sup_of_le_normalizer
    (matrixTorus_le_normalizer_positive k)

theorem positiveB_le_rootGenerated : positiveB k ≤ rootGenerated k := by
  apply sup_le _ (positiveGenerated_le_rootGenerated k)
  rintro x ⟨t, rfl⟩
  exact torusUnit_mem k t.toAdd

end Feit.TypeA4PairPositiveTorusSubgroupR23
