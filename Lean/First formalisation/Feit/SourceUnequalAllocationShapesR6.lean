import Feit.SourceUniformAllocationShapesR6
import Feit.SourceCovectorPartitionStatisticsR6

/-! Actual unequal two-fiber covectors for the shortest original string.
The original lengths are the full row sums k*(delta_a+delta_b), not a
concatenation. The chosen fiber is (k); the other fiber deletes exactly the
last row of length k. Source: unequal_staircases.tex 251--258, 282--289.
No character value, allocation coefficient or multiplicity is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalAllocationShapesR6
open SourceUniformAllocationShapesR6 SourceUniformNilpotentPartitionR6
open SourceUnequalNilpotentPartitionR6 PartitionJordanStringsR3
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3

def largePartition (k a b : ℕ) : YoungDiagram where
  cells := (unequalPartition k a b).cells.filter (fun c => c.1 + 1 < a)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨hxi,hyj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells,
      mem_unequalPartition] at h ⊢
    exact ⟨⟨by omega, hyj.trans_lt (h.1.2.trans_le
      (Nat.mul_le_mul_left k (Nat.add_le_add
        (Nat.sub_le_sub_left hxi a) (Nat.sub_le_sub_left hxi b))))⟩, by omega⟩

@[simp] theorem largePartition_rowLen (k a b i : ℕ) :
    (largePartition k a b).rowLen i =
      if i+1<a then k*((a-i)+(b-i)) else 0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change ((i,j) ∈ (unequalPartition k a b).cells.filter _) ↔ _
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_unequalPartition]
  split_ifs <;> omega

theorem largePartition_rows (k a b : ℕ) (hk : 0<k) :
    (largePartition k a b).colLen 0 = a-1 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
    largePartition_rowLen]
  by_cases hi : i+1<a
  · rw [if_pos hi]
    have hp := Nat.mul_pos hk (show 0<(a-i)+(b-i) by omega)
    omega
  · rw [if_neg hi]
    omega

theorem largePartition_rowLen_add (k a b i : ℕ) (hab : b<a) :
    (largePartition k a b).rowLen i =
      (SourceUniformAllocationShapesR6.largePartition k a).rowLen i + k*(b-i) := by
  rw [largePartition_rowLen, SourceUniformAllocationShapesR6.largePartition_rowLen]
  by_cases hi : i+1<a
  · simp only [if_pos hi, Nat.mul_add]
  · have hbi : b ≤ i := by omega
    simp only [if_neg hi, Nat.sub_eq_zero_of_le hbi, Nat.mul_zero, Nat.add_zero]

theorem shortest_length (k a b : ℕ) (ha : 0<a) (hab : b<a) :
    OrdinaryUnequalLengthsR6.lengths k a b (shortest a ha) = k :=
  OrdinaryUnequalLengthsR6.lengths_last k a b hab

theorem chosen_partition (k a b : ℕ) (hk : 0<k) (ha : 0<a) (hab : b<a)
    (c : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
    (hc : c.val=1) :
    CenteredFactorPartitionR6.shape
      (fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c) =
        uniformPartition k 1 := by
  apply SourceCovectorPartitionStatisticsR6.shape_eq_of_row_equiv _
    (fun s => OrdinaryUnequalLengthsR6.lengths_pos k a b hk s.val)
    (uniformPartition k 1)
    (((SourceUniformNilpotentPartitionR6.rowEquiv k 1 hk).trans
      (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (chosenStringsEquiv (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c hc))
  intro i
  have hi : i.val=0 := by
    have hh := i.isLt
    have he := uniformPartition_rows k 1 hk
    omega
  change (uniformPartition k 1).rowLen i.val =
    OrdinaryUnequalLengthsR6.lengths k a b (shortest a ha)
  rw [uniformPartition_rowLen, hi, shortest_length k a b ha hab]
  simp

theorem remaining_partition (k a b : ℕ) (hk : 0<k) (ha : 0<a)
    (c : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
    (hc : c.val=0) :
    CenteredFactorPartitionR6.shape
      (fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c) =
        largePartition k a b := by
  apply SourceCovectorPartitionStatisticsR6.shape_eq_of_row_equiv _
    (fun s => OrdinaryUnequalLengthsR6.lengths_pos k a b hk s.val)
    (largePartition k a b)
    (((finCongr (largePartition_rows k a b hk)).trans (remainingEquiv a ha)).trans
      (remainingStringsEquiv (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c hc))
  intro i
  have hi : i.val+1<a := by
    have hh := i.isLt
    have he := largePartition_rows k a b hk
    omega
  change (largePartition k a b).rowLen i.val = k*((a-i.val)+(b-i.val))
  rw [largePartition_rowLen, if_pos hi]

end Feit.SourceUnequalAllocationShapesR6
