import Feit.TypeA4PairPositiveFactorIntersectionR23
import Feit.TypeA4PairSimpleParabolicR23

/-! Actual normalization of the original K_i by the local simple parabolic.
The parameter, torus and simple-unit conjugations are derived on the same
matrices. No radical identification or global Bruhat rule is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveFactorNormalR23
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairSignedWeylActionR21 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveSimpleDecompositionR23 TypeA4PairPositiveFactorIntersectionR23
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairCorootTorusR21 TypeA4PairWeylUnitPowersR21 TypeA4PairSimpleParabolicR23

attribute [local instance] rootFintype

section Ring
variable (k : Type*) [CommRing k]

theorem rootRange_le_normalizer_factor (i : Fin 8) :
    (rootHom k i).range ≤
      Subgroup.normalizer (positiveConjugateGenerated k i : Set (Matrix Index Index k)ˣ) := by
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro a ⟨a, rfl⟩ g ⟨⟨⟨j, hij⟩, t, s⟩, rfl⟩
  have hmul : rootHom k i a * rootHom k i (Multiplicative.ofAdd t) =
      rootHom k i (Multiplicative.ofAdd (a.toAdd + t)) := by
    simp only [ofAdd_add, map_mul, ofAdd_toAdd]
  have he : rootHom k i a *
      (rootHom k i (Multiplicative.ofAdd t) * rootHom k j (Multiplicative.ofAdd s) *
        (rootHom k i (Multiplicative.ofAdd t))⁻¹) * (rootHom k i a)⁻¹ =
      (rootHom k i a * rootHom k i (Multiplicative.ofAdd t)) *
        rootHom k j (Multiplicative.ofAdd s) *
          (rootHom k i a * rootHom k i (Multiplicative.ofAdd t))⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
  rw [he, hmul]
  exact conjugate_root_mem k i j hij (a.toAdd + t) s

theorem positive_le_normalizer_factor (i : Fin 8) :
    positiveGenerated k ≤
      Subgroup.normalizer (positiveConjugateGenerated k i : Set (Matrix Index Index k)ˣ) := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨⟨j, s⟩, rfl⟩
  by_cases hij : i = j
  · subst j
    exact rootRange_le_normalizer_factor k i ⟨Multiplicative.ofAdd s, rfl⟩
  · have hj : rootHom k j (Multiplicative.ofAdd s) ∈ positiveConjugateGenerated k i := by
      simpa only [ofAdd_zero, map_one, one_mul, inv_one, mul_one] using
        conjugate_root_mem k i j hij 0 s
    exact (positiveConjugateGenerated k i).le_normalizer hj

theorem matrixTorus_le_normalizer_factor (i : Fin 8) :
    matrixTorus k ≤
      Subgroup.normalizer (positiveConjugateGenerated k i : Set (Matrix Index Index k)ˣ) := by
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro a ⟨a, rfl⟩ g ⟨⟨⟨j, hij⟩, t, s⟩, rfl⟩
  let C : MulAut (Matrix Index Index k)ˣ := MulAut.conj (torusUnit k a.toAdd)
  have hI : C (rootHom k i (Multiplicative.ofAdd t)) =
      rootHom k i (Multiplicative.ofAdd ((a.toAdd (basisRoot i).val).toMul.val * t)) :=
    torus_rootHom_conjugation k a.toAdd i t
  have hJ : C (rootHom k j (Multiplicative.ofAdd s)) =
      rootHom k j (Multiplicative.ofAdd ((a.toAdd (basisRoot j).val).toMul.val * s)) :=
    torus_rootHom_conjugation k a.toAdd j s
  change C (rootHom k i (Multiplicative.ofAdd t) * rootHom k j (Multiplicative.ofAdd s) *
    (rootHom k i (Multiplicative.ofAdd t))⁻¹) ∈ positiveConjugateGenerated k i
  rw [map_mul, map_mul, map_inv, hI, hJ]
  exact conjugate_root_mem k i j hij _ _

theorem positiveB_le_normalizer_factor (i : Fin 8) :
    positiveB k ≤
      Subgroup.normalizer (positiveConjugateGenerated k i : Set (Matrix Index Index k)ˣ) :=
  sup_le (matrixTorus_le_normalizer_factor k i) (positive_le_normalizer_factor k i)

theorem simpleUnit_conjugate_factor_mem (i : Fin 8) (g : (Matrix Index Index k)ˣ)
    (hg : g ∈ positiveConjugateGenerated k i) :
    simpleUnit k i * g * (simpleUnit k i)⁻¹ ∈ positiveConjugateGenerated k i := by
  apply (mem_positive_conjugate_positive_iff k i _).mp
  refine ⟨simpleUnit_positiveConjugateGenerated_map_le k i ⟨g, hg, rfl⟩, ?_⟩
  have ht : simpleUnit k i ^ 2 ∈ matrixTorus k := by
    rw [simpleUnit_sq_coroot]
    exact ⟨Multiplicative.ofAdd (corootPoint k (basisRoot i) (-1)), rfl⟩
  have hp : simpleUnit k i ^ 2 * g * (simpleUnit k i ^ 2)⁻¹ ∈ positiveGenerated k :=
    (Subgroup.mem_normalizer_iff.mp (matrixTorus_le_normalizer_positive k ht) g).mp
      (positiveConjugateGenerated_le_positive k i hg)
  simpa only [pow_two, mul_inv_rev, mul_assoc] using hp

theorem simpleUnit_mem_normalizer_factor (i : Fin 8) :
    simpleUnit k i ∈
      Subgroup.normalizer (positiveConjugateGenerated k i : Set (Matrix Index Index k)ˣ) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · exact simpleUnit_conjugate_factor_mem k i g
  · intro hg
    let C : MulAut (Matrix Index Index k)ˣ := MulAut.conj (simpleUnit k i)
    have hC4 : C ^ 4 = 1 := by
      change MulAut.conj (simpleUnit k i) ^ 4 = 1
      rw [← map_pow, simpleUnit_pow_four, map_one]
    have h4 : C (C (C (C g))) = g := by
      have he := congrArg (fun f : MulAut (Matrix Index Index k)ˣ => f g) hC4
      simpa only [pow_succ, pow_zero, MulAut.mul_apply, MulAut.one_apply] using he
    have h1 := simpleUnit_conjugate_factor_mem k i (C g) hg
    have h2 := simpleUnit_conjugate_factor_mem k i (C (C g)) h1
    have h3 := simpleUnit_conjugate_factor_mem k i (C (C (C g))) h2
    change C (C (C (C g))) ∈ positiveConjugateGenerated k i at h3
    rwa [h4] at h3

end Ring

section Field
variable (k : Type*) [Field k]

theorem factor_le_simpleParabolic (i : Fin 8) :
    positiveConjugateGenerated k i ≤ simpleParabolic k i :=
  (positiveConjugateGenerated_le_positive k i).trans
    ((le_sup_right : positiveGenerated k ≤ positiveB k).trans
      (positiveB_le_simpleParabolic k i))

theorem simpleParabolic_le_normalizer_factor (i : Fin 8) :
    simpleParabolic k i ≤
      Subgroup.normalizer (positiveConjugateGenerated k i : Set (Matrix Index Index k)ˣ) := by
  change positiveB k ⊔ Subgroup.closure {simpleUnit k i} ≤ _
  refine sup_le (positiveB_le_normalizer_factor k i) ?_
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases Set.mem_singleton_iff.mp hg with rfl
  exact simpleUnit_mem_normalizer_factor k i

theorem factor_normal_in_simpleParabolic (i : Fin 8) :
    ((positiveConjugateGenerated k i).subgroupOf (simpleParabolic k i)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (factor_le_simpleParabolic k i)).mpr
    (simpleParabolic_le_normalizer_factor k i)

end Field
end Feit.TypeA4PairPositiveFactorNormalR23
