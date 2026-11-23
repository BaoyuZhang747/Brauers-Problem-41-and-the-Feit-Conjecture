import Feit.SourceCovectorPartitionStatisticsR6
import Feit.FiniteSignedProductVectorR6

/-! The leading weighted shape of the actual uniform Adams factors is the
actual centered covector partition. Equality is proved from the literal row
sums and the original support-degree sum, not supplied as a coefficient input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformWeightedCovectorR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open FiniteSchurMonomialSupportR6 StaircaseYoungDiagramsR2
open SourceUniformNilpotentPartitionR6 CenteredFactorPartitionR6

variable {O : Type*} [Fintype O]
  (w : O → ℕ) (k a n : ℕ) (hw : (∑ o, w o) = k) (hn : a ≤ n)
  (nu : O → Shapes n (staircase a).card)
  (hnu : ∀ o, diagram (nu o) = staircase a)

include hw hn hnu in
theorem weighted_diagram :
    diagram (weightedShape w (fun _ => (staircase a).card) nu) = uniformPartition k a := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    diagram_rowLen, uniformPartition_rowLen]
  by_cases hi : i < n
  · rw [dif_pos hi]
    have hr (o : O) : rows (nu o) ⟨i,hi⟩ = a-i := by
      rw [← diagram_rowLen_fin, hnu o, staircase_rowLen]
    simp only [weightedShape_rows, hr, ← Finset.sum_mul, hw]
  · rw [dif_neg hi, Nat.sub_eq_zero_of_le (hn.trans (Nat.le_of_not_gt hi)), Nat.mul_zero]

include hw hn hnu in
theorem weighted_covector (hk : 0 < k) :
    diagram (weightedShape w (fun _ => (staircase a).card) nu) =
      shape (CenteredUnipotentCharacterValuesR2.uniformLengths k a) := by
  rw [weighted_diagram w k a n hw hn nu hnu,
    SourceCovectorPartitionStatisticsR6.uniform_shape k a hk]

include hw in
theorem weighted_transpose_shape (hcard : (staircase a).card ≤ n) :
    diagram (weightedShape w (fun _ => (staircase a).card)
      (FiniteSignedProductVectorR6.transposeShape n (fun _ : O => staircase a) (fun _ => hcard))) =
      uniformPartition k a := by
  have ha : a ≤ n := by
    have hh : (staircase a).colLen 0 = a := by
      rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen, Nat.sub_zero]
    exact (hh ▸ PartitionShapeEquivalenceR3.colLen_le_card (staircase a) 0).trans hcard
  apply weighted_diagram w k a n hw ha
  intro o
  rw [FiniteSignedProductVectorR6.transposeShape_diagram, staircase_transpose]

end Feit.SourceUniformWeightedCovectorR6
