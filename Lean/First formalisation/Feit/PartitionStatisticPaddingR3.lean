import Feit.CharacteristicBasisNormalizationR3
import Feit.StaircaseSchurCoefficientR3

/-! Exact agreement of the genuine diagram statistic with finite padded rows.
This connects the characteristic-basis normalization to actual Shapes indices
and to the earlier staircase coefficient expression. No statistic equality or
normalization convention is supplied as an input.
-/
noncomputable section
open scoped BigOperators
namespace Feit.PartitionStatisticPaddingR3
open FiniteGreenAlphabetR3 FiniteHomogeneousSymmetricR3
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open CharacteristicBasisNormalizationR3

theorem partitionStatistic_eq_sum_rows (μ : YoungDiagram) (n : ℕ)
    (hn : μ.colLen 0 ≤ n) :
    partitionStatistic μ = ∑ i : Fin n, i.val * μ.rowLen i.val := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last,
        FiniteSchurPaddingR3.rowLen_eq_zero_of_length_le μ n hn, mul_zero, add_zero] using ih

theorem partitionStatistic_diagram {n k : ℕ} (μ : Shapes n k) :
    partitionStatistic (diagram μ) = ∑ i : Fin n, i.val * rows μ i := by
  rw [partitionStatistic_eq_sum_rows (diagram μ) n (diagram_height_le μ)]
  simp only [diagram_rowLen_fin]

theorem partitionStatistic_eq_staircaseStatistic {k : ℕ} (μ : PartitionOf k) :
    partitionStatistic μ.val = StaircaseSchurCoefficientR3.statistic μ := by
  apply partitionStatistic_eq_sum_rows
  simpa only [μ.property] using colLen_le_card μ.val 0

theorem weightedStatistic_shapes {O : Type*} [Fintype O] (d : O → ℕ)
    {n : ℕ} {k : O → ℕ} (μ : ∀ o, Shapes n (k o)) :
    weightedStatistic d (fun o => diagram (μ o)) =
      ∑ o, d o * (∑ i : Fin n, i.val * rows (μ o) i) := by
  simp only [weightedStatistic, partitionStatistic_diagram]

theorem normalizingScalar_shapes {O : Type*} [Fintype O] (d : O → ℕ) (Q : ℚ)
    {n : ℕ} {k : O → ℕ} (μ : ∀ o, Shapes n (k o)) :
    normalizingScalar d Q (fun o => diagram (μ o)) =
      Q ^ (-((∑ o, d o * (∑ i : Fin n, i.val * rows (μ o) i)) : ℤ)) := by
  rw [normalizingScalar, weightedStatistic_shapes]
  simp only [Nat.cast_sum, Nat.cast_mul]

end Feit.PartitionStatisticPaddingR3
