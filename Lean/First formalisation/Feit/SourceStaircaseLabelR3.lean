import Feit.StaircasePartitionModelR3
import Feit.StaircaseSchurCoefficientR3

/-! The literal staircase label at the total dimension of the original source
strings. This removes only a dimension cast: the cells, rows and transposition
are those of the actual staircase diagram. No character identification or
multiplicity premise is introduced. -/

noncomputable section
namespace Feit.SourceStaircaseLabelR3
open scoped BigOperators
open StaircaseYoungDiagramsR2 StaircasePartitionModelR3 PartitionJordanStringsR3
open CenteredUnipotentCharacterValuesR2

def dimension (a : ℕ) : ℕ := ∑ i, uniformLengths 1 a i

theorem dimension_eq_card (a : ℕ) : dimension a = (staircase a).card := by
  rw [← sum_lengths]
  exact ((rowEquiv a).sum_comp (uniformLengths 1 a)).symm.trans
    (Finset.sum_congr rfl (fun i _ => (row_lengths a i).symm))

theorem dimension_pos (a : ℕ) (ha : 0 < a) : 0 < dimension a := by
  apply Finset.sum_pos'
  · intro i _
    exact Nat.zero_le _
  · exact ⟨⟨0, ha⟩, Finset.mem_univ _, by simpa [uniformLengths] using ha⟩

def partition (a : ℕ) : PartitionOf (dimension a) :=
  ⟨staircase a, (dimension_eq_card a).symm⟩

@[simp] theorem partition_val (a : ℕ) : (partition a).val = staircase a := rfl

@[simp] theorem partition_transpose (a : ℕ) :
    PartitionShapeEquivalenceR3.partitionTranspose (partition a) = partition a := by
  apply Subtype.ext
  exact staircase_transpose a

theorem partition_lengths (a : ℕ) (i : Row (partition a).val) :
    lengths (partition a).val i = uniformLengths 1 a (rowEquiv a i) := row_lengths a i

end Feit.SourceStaircaseLabelR3
