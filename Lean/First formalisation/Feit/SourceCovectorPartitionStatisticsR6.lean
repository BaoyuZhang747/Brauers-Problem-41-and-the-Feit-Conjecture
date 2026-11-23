import Feit.SourceUniformNilpotentPartitionR6
import Feit.SourceUnequalNilpotentPartitionR6
import Feit.CenteredFactorPartitionR6
import Feit.ThetaSchurEnnolaSignR6

/-! The actual centered covector partitions are the literal manuscript row
partitions. Their statistics equal the original weighted staircase statistics,
so the genuine GU global sign cancels the theta-functional normalization.
No character value, omega identity or multiplicity is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceCovectorPartitionStatisticsR6
open PartitionJordanStringsR3 CenteredFactorPartitionR6
open SourceUniformNilpotentPartitionR6 SourceUnequalNilpotentPartitionR6
open StaircaseYoungDiagramsR2 FiniteGreenAlphabetR3 PartitionStatisticPaddingR3

theorem shape_eq_of_row_equiv {S : Type} [Fintype S] [DecidableEq S]
    (ls : S → ℕ) (hp : ∀ s, 0 < ls s) (mu : YoungDiagram)
    (e : Row mu ≃ S) (he : ∀ i, lengths mu i = ls (e i)) :
    shape ls = mu := by
  let f := (CenteredJordanSumR2.shiftOperator ls ℚ).mulVecLin
  have hm := ActualJordanModelUniquenessR3.actual_shift_model ℚ ls
  exact ActualPartitionModelR3.model_unique ℚ f _ _
    (JordanStringReindexR3.model_reindex ℚ ls (lengths (shape ls))
      (rowEquiv ls hp) (row_length ls hp) f hm)
    (JordanStringReindexR3.model_reindex ℚ ls (lengths mu) e he f hm)

theorem uniform_shape (k a : ℕ) (hk : 0 < k) :
    shape (CenteredUnipotentCharacterValuesR2.uniformLengths k a) = uniformPartition k a :=
  shape_eq_of_row_equiv _ (fun s => Nat.mul_pos hk (by have := s.isLt; omega)) _
    (SourceUniformNilpotentPartitionR6.rowEquiv k a hk)
    (SourceUniformNilpotentPartitionR6.row_lengths k a hk)

theorem unequal_shape (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    shape (OrdinaryUnequalLengthsR6.lengths k a b) = unequalPartition k a b :=
  shape_eq_of_row_equiv _ (OrdinaryUnequalLengthsR6.lengths_pos k a b hk) _
    (SourceUnequalNilpotentPartitionR6.rowEquiv k a b hk)
    (SourceUnequalNilpotentPartitionR6.row_lengths k a b hk hba)

private theorem staircase_height (a : ℕ) : (staircase a).colLen 0 = a := by
  rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen, Nat.sub_zero]

theorem uniform_statistic (k a : ℕ) (hk : 0 < k) :
    partitionStatistic (uniformPartition k a) = k * partitionStatistic (staircase a) := by
  rw [partitionStatistic_eq_sum_rows _ a (le_of_eq (uniformPartition_rows k a hk)),
    partitionStatistic_eq_sum_rows _ a (le_of_eq (staircase_height a)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [uniformPartition_rowLen, staircase_rowLen]
  ring

theorem unequal_statistic (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    partitionStatistic (unequalPartition k a b) =
      k * partitionStatistic (staircase a) + k * partitionStatistic (staircase b) := by
  rw [partitionStatistic_eq_sum_rows _ a (le_of_eq (unequalPartition_rows k a b hk)),
    partitionStatistic_eq_sum_rows _ a (le_of_eq (staircase_height a)),
    partitionStatistic_eq_sum_rows _ a (by rw [staircase_height]; exact hba),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [unequalPartition_rowLen k a b hba, staircase_rowLen, staircase_rowLen]
  ring

theorem uniform_covector_statistic (k a : ℕ) (hk : 0 < k)
    (hp : ∀ s, 0 < CenteredUnipotentCharacterValuesR2.uniformLengths k a s) :
    StaircaseSchurCoefficientR3.statistic
      (partition (CenteredUnipotentCharacterValuesR2.uniformLengths k a) hp) =
      k * partitionStatistic (staircase a) := by
  rw [← partitionStatistic_eq_staircaseStatistic]
  change partitionStatistic (shape _) = _
  rw [uniform_shape k a hk, uniform_statistic k a hk]

theorem unequal_covector_statistic (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a)
    (hp : ∀ s, 0 < OrdinaryUnequalLengthsR6.lengths k a b s) :
    StaircaseSchurCoefficientR3.statistic
      (partition (OrdinaryUnequalLengthsR6.lengths k a b) hp) =
      k * partitionStatistic (staircase a) + k * partitionStatistic (staircase b) := by
  rw [← partitionStatistic_eq_staircaseStatistic]
  change partitionStatistic (shape _) = _
  rw [unequal_shape k a b hk hba, unequal_statistic k a b hk hba]

theorem uniform_unitary_signs {R : Type*} [CommRing R] (k a : ℕ) (hk : 0 < k)
    (hp : ∀ s, 0 < CenteredUnipotentCharacterValuesR2.uniformLengths k a s) :
    (-1 : R)^(OrdinaryUniformTorusLabelR6.rank k a / 2 + k * partitionStatistic (staircase a)) *
      (-1 : R)^((∑ s, CenteredUnipotentCharacterValuesR2.uniformLengths k a s)/2 +
        StaircaseSchurCoefficientR3.statistic
          (partition (CenteredUnipotentCharacterValuesR2.uniformLengths k a) hp)) = 1 := by
  rw [uniform_covector_statistic k a hk hp, OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank]
  exact ThetaSchurEnnolaSignR6.neg_one_power_square _

theorem unequal_unitary_signs {R : Type*} [CommRing R] (k a b : ℕ)
    (hk : 0 < k) (hba : b ≤ a) (hp : ∀ s, 0 < OrdinaryUnequalLengthsR6.lengths k a b s) :
    (-1 : R)^(FiniteSourceTwoColourTorusR6.rank k a b / 2 +
        k * partitionStatistic (staircase a) + k * partitionStatistic (staircase b)) *
      (-1 : R)^((∑ s, OrdinaryUnequalLengthsR6.lengths k a b s)/2 +
        StaircaseSchurCoefficientR3.statistic
          (partition (OrdinaryUnequalLengthsR6.lengths k a b) hp)) = 1 := by
  rw [unequal_covector_statistic k a b hk hba hp,
    OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hba, ← Nat.add_assoc]
  exact ThetaSchurEnnolaSignR6.neg_one_power_square _

end Feit.SourceCovectorPartitionStatisticsR6
