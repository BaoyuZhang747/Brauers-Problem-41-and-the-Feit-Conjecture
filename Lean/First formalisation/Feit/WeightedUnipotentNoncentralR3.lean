import Feit.WeightedUnipotentSpecialLinearR2
import Feit.WeightedUnipotentPGroupR2
import Feit.CentralSimplePSubgroupNormalizerR2

/-!
The actual positive-weight subgroup of SL contains an explicit noncentral
transvection whenever its support permits one off-diagonal matrix entry.
For a finite coefficient field it is an actual p-group. Consequently its
normalizer, and the literal normalizer-character stabilizer, are proper
under the explicit perfect/simple-central-quotient hypotheses on SL.
No classification theorem or low-rank exception is implicit in those inputs.
-/

noncomputable section
namespace Feit.WeightedUnipotentNoncentralR3

open WeightedMatrixFiltrationR2 MatrixWeightTracePairingR2
open WeightedUnipotentSubgroupsR2 WeightedUnipotentSpecialLinearR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The permitted matrix unit gives a literal transvection in the SL image. -/
theorem transvection_mem (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (i j : n) (hij : a ≤ w i - w j) (hne : i ≠ j) (b : K) :
    Matrix.SpecialLinearGroup.transvection hne b ∈
      specialLinearSubgroup (K := K) w a ha := by
  have hx : Matrix.single i j b ∈ filtration K w a :=
    grade_le_filtration w a (w i - w j) hij (single_mem_grade w i j b)
  refine ⟨⟨oneAddUnit w a ha _ hx, oneAddUnit_mem w a ha _ hx⟩, ?_⟩
  apply Subtype.ext
  exact (oneAddUnit_val w a ha _ hx).trans
    (Matrix.SpecialLinearGroup.transvection_coe hne b).symm

/-- Noncentrality is proved in the actual ambient special linear group. -/
theorem not_le_center (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (i j : n) (hij : a ≤ w i - w j) :
    ¬ specialLinearSubgroup (K := K) w a ha ≤
      Subgroup.center (Matrix.SpecialLinearGroup n K) := by
  have hne : i ≠ j := by intro h; subst j; simp only [sub_self] at hij; omega
  intro hc
  have ht := hc (transvection_mem (K := K) w a ha i j hij hne 1)
  exact one_ne_zero ((Matrix.SpecialLinearGroup.transvection_mem_center_iff hne 1).mp ht)

theorem isPGroup [Finite K] (p : ℕ) [CharP K p]
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    IsPGroup p (specialLinearSubgroup (K := K) w a ha) :=
  (isPGroup_unitSubgroup K p w a ha).of_surjective
    (toSpecialLinear (K := K) w a ha).rangeRestrict
    (toSpecialLinear (K := K) w a ha).rangeRestrict_surjective

/-- The central-simple ambient hypotheses remain visible. -/
theorem normalizer_lt_top [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [Group.IsPerfect (Matrix.SpecialLinearGroup n K)]
    [IsSimpleGroup (Matrix.SpecialLinearGroup n K ⧸
      Subgroup.center (Matrix.SpecialLinearGroup n K))]
    (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (i j : n) (hij : a ≤ w i - w j) :
    Subgroup.normalizer
      (specialLinearSubgroup (K := K) w a ha : Set (Matrix.SpecialLinearGroup n K)) < ⊤ :=
  CentralSimplePSubgroupNormalizerR2.normalizer_lt_top p _
    (isPGroup p w a ha) (not_le_center w a ha i j hij)

section Centered

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- One actual centered string of length at least two works for both U1 and U2. -/
theorem centered_not_le_center (lengths : S → ℕ) (a : ℤ) (ha : 0 < a)
    (ha2 : a ≤ 2) (s : S) (hs : 2 ≤ lengths s) :
    ¬ specialLinearSubgroup (K := K) (CenteredJordanSumR2.weights lengths) a ha ≤
      Subgroup.center (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K) := by
  apply not_le_center (CenteredJordanSumR2.weights lengths) a ha
    (⟨s, ⟨0, by omega⟩⟩ : CenteredJordanSumR2.Index lengths)
    (⟨s, ⟨1, by omega⟩⟩ : CenteredJordanSumR2.Index lengths)
  dsimp [CenteredJordanSumR2.weights, CenteredJordanStringsR2.weight]
  omega

theorem centered_normalizer_lt_top [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (lengths : S → ℕ)
    [Group.IsPerfect (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K)]
    [IsSimpleGroup (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K ⧸
      Subgroup.center (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K))]
    (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2) (s : S) (hs : 2 ≤ lengths s) :
    Subgroup.normalizer
      (specialLinearSubgroup (K := K) (CenteredJordanSumR2.weights lengths) a ha :
        Set (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K)) < ⊤ :=
  CentralSimplePSubgroupNormalizerR2.normalizer_lt_top p _
    (isPGroup p _ a ha) (centered_not_le_center lengths a ha ha2 s hs)

end Centered

section Character

variable {K n : Type} [Field K] [Finite K] [Fintype n] [DecidableEq n]

theorem pair_stabilizer_lt_top (p : ℕ) [Fact p.Prime] [CharP K p]
    [Group.IsPerfect (Matrix.SpecialLinearGroup n K)]
    [IsSimpleGroup (Matrix.SpecialLinearGroup n K ⧸
      Subgroup.center (Matrix.SpecialLinearGroup n K))]
    (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (i j : n) (hij : a ≤ w i - w j)
    (η : Irr (specialLinearSubgroup (K := K) w a ha)) :
    (IsotypicStabilizerTraceR2.inclusion _ η).range < ⊤ :=
  CentralSimplePSubgroupNormalizerR2.pair_stabilizer_lt_top _ η p
    (isPGroup p w a ha) (not_le_center w a ha i j hij)

theorem centered_pair_stabilizer_lt_top {S : Type} [Fintype S] [DecidableEq S]
    (p : ℕ) [Fact p.Prime] [CharP K p] (lengths : S → ℕ)
    [Group.IsPerfect (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K)]
    [IsSimpleGroup (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K ⧸
      Subgroup.center (Matrix.SpecialLinearGroup (CenteredJordanSumR2.Index lengths) K))]
    (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2) (s : S) (hs : 2 ≤ lengths s)
    (η : Irr (specialLinearSubgroup (K := K) (CenteredJordanSumR2.weights lengths) a ha)) :
    (IsotypicStabilizerTraceR2.inclusion _ η).range < ⊤ :=
  CentralSimplePSubgroupNormalizerR2.pair_stabilizer_lt_top _ η p
    (isPGroup p _ a ha) (centered_not_le_center lengths a ha ha2 s hs)

end Character
end Feit.WeightedUnipotentNoncentralR3
