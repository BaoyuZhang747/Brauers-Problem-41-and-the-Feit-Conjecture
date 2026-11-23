import Feit.TypeA4PairNormalizerWordFactorizationR24
import Feit.TypeA4PairPositiveWordMembershipR24

/-! One literal torus-word expression for the inverse normalizer element
fixes the root sign before all parameters. Either every inverse positive
parameter or every inverse opposite parameter belongs to the existing U.
No global Bruhat relation or identification with a Carter group is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairNormalizerRootDichotomyR24
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairTorusMatricesR21 TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairQuarterTurnUnitR21 TypeA4PairTorusWeylSubgroupR23
open TypeA4PairRootWordCoverageR22 TypeA4PairWeylPermutationGenerationR23
open TypeA4PairWeylRootSignsR23 TypeA4PairWordRootCentralizerR22
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairRankOneConjugationR21 TypeA4PairNormalizerWordFactorizationR24
open TypeA4PairPositiveWordMembershipR24

attribute [local instance] rootFintype

theorem wordPermutation_cons_basisRoot (w : List (Fin 8)) (i : Fin 8) :
    wordPermutation (i :: w) (basisRoot i) =
      negRoot (wordPermutation w (basisRoot i)) := by
  rw [wordPermutation_cons, Equiv.Perm.mul_apply]
  exact weyl_negRoot (TypeA4PairActualWeylR21.wordWeyl w) (basisRoot i)

variable (k : Type*) [Field k]

theorem inverse_root_parameter_dichotomy (n : (Matrix Index Index k)ˣ)
    (hn : n ∈ matrixN k) (i : Fin 8) :
    (∀ a : k, n⁻¹ * rootHom k i (Multiplicative.ofAdd a) * n ∈ positiveGenerated k) ∨
      (∀ a : k, n⁻¹ * oppositeRootHom k i (Multiplicative.ofAdd a) * n ∈
        positiveGenerated k) := by
  obtain ⟨t, w, he⟩ := (mem_matrixN_iff_exists_torus_word k n⁻¹).mp
    ((matrixN k).inv_mem hn)
  have hn' : n = (torusUnit k t * wordUnit k w)⁻¹ := by rw [he, inv_inv]
  have hconj (x : (Matrix Index Index k)ˣ) : n⁻¹ * x * n =
      torusUnit k t * (wordUnit k w * x * (wordUnit k w)⁻¹) * (torusUnit k t)⁻¹ := by
    rw [hn', inv_inv, mul_inv_rev]
    simp only [mul_assoc]
  have hT : torusUnit k t ∈
      Subgroup.normalizer (positiveGenerated k : Set (Matrix Index Index k)ˣ) :=
    matrixTorus_le_normalizer_positive k ⟨Multiplicative.ofAdd t, rfl⟩
  by_cases hp : Positive (wordPermutation w (basisRoot i))
  · left
    intro a
    rw [hconj]
    change torusUnit k t * wordRootHom k w i (Multiplicative.ofAdd a) *
      (torusUnit k t)⁻¹ ∈ positiveGenerated k
    exact (Subgroup.mem_normalizer_iff.mp hT _).mp
      (wordRootHom_mem_positive k w i a hp)
  · right
    have hp' : Positive (wordPermutation (i :: w) (basisRoot i)) := by
      rw [wordPermutation_cons_basisRoot]
      exact (positive_negRoot_iff _).mpr hp
    intro a
    have hY : wordRootHom k (i :: w) i (Multiplicative.ofAdd (-a)) =
        wordUnit k w * oppositeRootHom k i (Multiplicative.ofAdd a) *
          (wordUnit k w)⁻¹ := by
      rw [wordRootHom_apply, wordUnit_cons, mul_inv_rev]
      calc
        _ = wordUnit k w *
            (simpleUnit k i * rootHom k i (Multiplicative.ofAdd (-a)) *
              (simpleUnit k i)⁻¹) * (wordUnit k w)⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [simpleUnit_rootHom_conjugation, neg_neg]
    rw [hconj, ← hY]
    exact (Subgroup.mem_normalizer_iff.mp hT _).mp
      (wordRootHom_mem_positive k (i :: w) i (-a) hp')

end Feit.TypeA4PairNormalizerRootDichotomyR24
