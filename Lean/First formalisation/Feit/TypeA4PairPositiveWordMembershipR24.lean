import Feit.TypeA4PairRootNegationTransportR24
import Feit.TypeA4PairWeylRootSignsR23
import Feit.TypeA4PairWordRootTransportR22
import Mathlib.Data.List.Induction

/-! Every literal transported simple parameter with a positive original
root label lies in the original positive generated subgroup. The proof
keeps positive and negative conclusions together along the same word;
only its strictly shorter predecessor is used in each induction step.
This does not identify parameters obtained from different words. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveWordMembershipR24
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20
open TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairQuarterTurnUnitR21
open TypeA4PairRootWordCoverageR22 TypeA4PairWeylPermutationGenerationR23
open TypeA4PairWeylRootSignsR23 TypeA4PairWordRootCentralizerR22
open TypeA4PairWordRootTransportR22 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveSimpleDecompositionR23 TypeA4PairPositiveFactorNormalR23
open TypeA4PairNegativeGeneratedHeightR23 TypeA4PairRankOneConjugationR21
open TypeA4PairPositiveKernelTorusR24 TypeA4PairRootNegationTransportR24

attribute [local instance] rootFintype

theorem simple_reflection_negRoot (j : Fin 8) (r : Root) :
    reflectionPerm (basisRoot j) (negRoot r) =
      negRoot (reflectionPerm (basisRoot j) r) := by
  apply Subtype.ext
  change simpleReflection j (negRoot r).val =
    (negRoot (reflectionPerm (basisRoot j) r)).val
  rw [negRoot_val, negRoot_val]
  exact map_neg (simpleReflection j) r.val

theorem wordPermutation_append_singleton_apply (w : List (Fin 8)) (j : Fin 8)
    (r : Root) :
    wordPermutation (w ++ [j]) r = reflectionPerm (basisRoot j) (wordPermutation w r) := by
  apply Subtype.ext
  rw [wordPermutation_val, wordAction_append_singleton, LinearEquiv.mul_apply]
  change simpleReflection j (wordAction w r.val) =
    simpleReflection j (wordPermutation w r).val
  rw [wordPermutation_val]

theorem positive_ne_neg_simple_val (j : Fin 8) (r : Root) (hr : Positive r) :
    r.val ≠ -(basisRoot j).val := by
  intro he
  have hroot : r = negRoot (basisRoot j) :=
    Subtype.ext (he.trans (negRoot_val (basisRoot j)).symm)
  rw [hroot] at hr
  exact (positive_negRoot_iff (basisRoot j)).mp hr (positive_simple j)

variable (k : Type*) [Field k]

theorem wordRootHom_append_singleton (w : List (Fin 8)) (i j : Fin 8) (a : k) :
    wordRootHom k (w ++ [j]) i (Multiplicative.ofAdd a) =
      simpleUnit k j * wordRootHom k w i (Multiplicative.ofAdd a) *
        (simpleUnit k j)⁻¹ := by
  simp only [wordRootHom_apply, wordUnit_append, wordUnit_cons, wordUnit_nil,
    one_mul, mul_inv_rev, mul_assoc]

theorem positive_nonexceptional_conjugates (j : Fin 8) (r : Root)
    (hr : Positive r) (hne : r ≠ basisRoot j) (g : (Matrix Index Index k)ˣ)
    (hg : g ∈ positiveGenerated k) (hfixed : KernelTorusFixed k r.val g) :
    simpleUnit k j * g * (simpleUnit k j)⁻¹ ∈ positiveGenerated k ∧
      (simpleUnit k j)⁻¹ * g * simpleUnit k j ∈ positiveGenerated k := by
  have hK : g ∈ positiveConjugateGenerated k j :=
    mem_factor_of_kernel_fixed k r j (fun he => hne (Subtype.ext he))
      (positive_ne_neg_simple_val j r hr) g hg hfixed
  have hN := simpleUnit_mem_normalizer_factor k j
  exact ⟨positiveConjugateGenerated_le_positive k j
      ((Subgroup.mem_normalizer_iff.mp hN g).mp hK),
    positiveConjugateGenerated_le_positive k j
      ((Subgroup.mem_normalizer_iff''.mp hN g).mp hK)⟩

theorem wordRootHom_signed_membership (w : List (Fin 8)) (i : Fin 8) (a : k) :
    (Positive (wordPermutation w (basisRoot i)) →
      wordRootHom k w i (Multiplicative.ofAdd a) ∈ positiveGenerated k) ∧
    (¬ Positive (wordPermutation w (basisRoot i)) →
      unitNegation k (wordRootHom k w i (Multiplicative.ofAdd a)) ∈ positiveGenerated k) := by
  refine List.reverseRecOn w ?_ ?_
  · constructor
    · intro _
      simpa only [wordRootHom_apply, wordUnit_nil, inv_one, one_mul, mul_one] using
        root_mem_positiveGenerated k i a
    · intro hn
      exact False.elim (hn (positive_simple i))
  · intro w j ih
    let r : Root := wordPermutation w (basisRoot i)
    let g : (Matrix Index Index k)ˣ := wordRootHom k w i (Multiplicative.ofAdd a)
    change (Positive r → g ∈ positiveGenerated k) ∧
      (¬ Positive r → unitNegation k g ∈ positiveGenerated k) at ih
    have hfixed : KernelTorusFixed k r.val g := by
      dsimp only [r, g]
      rw [wordPermutation_val]
      exact kernelTorusFixed_wordRootHom k w i a
    rw [wordPermutation_append_singleton_apply, wordRootHom_append_singleton]
    change (Positive (reflectionPerm (basisRoot j) r) →
        simpleUnit k j * g * (simpleUnit k j)⁻¹ ∈ positiveGenerated k) ∧
      (¬ Positive (reflectionPerm (basisRoot j) r) →
        unitNegation k (simpleUnit k j * g * (simpleUnit k j)⁻¹) ∈ positiveGenerated k)
    by_cases hr : Positive r
    · have hg := ih.1 hr
      by_cases he : r = basisRoot j
      · have hn : ¬ Positive (reflectionPerm (basisRoot j) r) := by
          rw [he]
          exact fun hp => (positive_negRoot_iff (basisRoot j)).mp hp (positive_simple j)
        obtain ⟨b, hb⟩ := exists_simple_parameter_of_kernel_fixed k j g hg (he ▸ hfixed)
        refine ⟨fun hp => False.elim (hn hp), fun _ => ?_⟩
        rw [hb, simpleUnit_rootHom_conjugation, unitNegation_oppositeRootHom]
        exact root_mem_positiveGenerated k j (-b)
      · have hp := simple_reflection_positive j r hr he
        have hm := (positive_nonexceptional_conjugates k j r hr he g hg hfixed).1
        exact ⟨fun _ => hm, fun hn => False.elim (hn hp)⟩
    · have hg := ih.2 hr
      have hp : Positive (negRoot r) := (positive_negRoot_iff r).mpr hr
      have hfixedNeg : KernelTorusFixed k (negRoot r).val (unitNegation k g) := by
        rw [negRoot_val]
        exact kernelTorusFixed_neg_label k r.val (unitNegation k g)
          (kernelTorusFixed_unitNegation k r.val g hfixed)
      have hdelta : unitNegation k (simpleUnit k j * g * (simpleUnit k j)⁻¹) =
          (simpleUnit k j)⁻¹ * unitNegation k g * simpleUnit k j := by
        rw [map_mul, map_mul, map_inv, unitNegation_simpleUnit, inv_inv]
      by_cases he : negRoot r = basisRoot j
      · have hr' : r = negRoot (basisRoot j) := by
          calc
            r = negRoot (negRoot r) := (negRoot_involutive r).symm
            _ = negRoot (basisRoot j) := congrArg negRoot he
        have hs : reflectionPerm (basisRoot j) r = basisRoot j := by
          rw [hr']
          exact reflection_twice (basisRoot j) (basisRoot j)
        have hp' : Positive (reflectionPerm (basisRoot j) r) := by
          rw [hs]
          exact positive_simple j
        obtain ⟨b, hb⟩ := exists_simple_parameter_of_kernel_fixed k j
          (unitNegation k g) hg (he ▸ hfixedNeg)
        have hval : simpleUnit k j * g * (simpleUnit k j)⁻¹ =
            rootHom k j (Multiplicative.ofAdd (-b)) := by
          have hh : unitNegation k (simpleUnit k j * g * (simpleUnit k j)⁻¹) =
              oppositeRootHom k j (Multiplicative.ofAdd (-b)) := by
            rw [hdelta, hb, simpleUnit_inv_rootHom_conjugation]
          have hh' := congrArg (unitNegation k) hh
          change unitNegation k (unitNegation k (simpleUnit k j * g * (simpleUnit k j)⁻¹)) =
            unitNegation k (oppositeRootHom k j (Multiplicative.ofAdd (-b))) at hh'
          rw [unitNegation_involutive k _, unitNegation_oppositeRootHom] at hh'
          exact hh'
        refine ⟨fun _ => ?_, fun hn => False.elim (hn hp')⟩
        rw [hval]
        exact root_mem_positiveGenerated k j (-b)
      · have hn : ¬ Positive (reflectionPerm (basisRoot j) r) := by
          have hh := simple_reflection_positive j (negRoot r) hp he
          rw [simple_reflection_negRoot] at hh
          exact (positive_negRoot_iff _).mp hh
        have hm := (positive_nonexceptional_conjugates k j (negRoot r) hp he
          (unitNegation k g) hg hfixedNeg).2
        refine ⟨fun hp' => False.elim (hn hp'), fun _ => ?_⟩
        rw [hdelta]
        exact hm

theorem wordRootHom_mem_positive (w : List (Fin 8)) (i : Fin 8) (a : k)
    (hpos : Positive (wordPermutation w (basisRoot i))) :
    wordRootHom k w i (Multiplicative.ofAdd a) ∈ positiveGenerated k :=
  (wordRootHom_signed_membership k w i a).1 hpos

theorem wordRootHom_mem_negative (w : List (Fin 8)) (i : Fin 8) (a : k)
    (hneg : ¬ Positive (wordPermutation w (basisRoot i))) :
    wordRootHom k w i (Multiplicative.ofAdd a) ∈ negativeGenerated k :=
  (mem_negativeGenerated_iff_negation k _).mpr
    ((wordRootHom_signed_membership k w i a).2 hneg)

end Feit.TypeA4PairPositiveWordMembershipR24
