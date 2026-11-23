import Feit.ActualPartitionModelR3
import Feit.JordanStringReindexR3
import Feit.StaircaseYoungDiagramsR2
import Feit.CenteredUnipotentCharacterValuesR2

/-! The actual self-transpose staircase diagram has precisely the original
source string lengths a,a-1,...,1. This identifies its genuine Jordan model,
without a general Jordan-existence input or a character-label assumption. -/

noncomputable section
namespace Feit.StaircasePartitionModelR3
open StaircaseYoungDiagramsR2 PartitionJordanStringsR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open ActualPartitionModelR3 ActualJordanModelUniquenessR3

@[simp] theorem staircase_colLen (a k : ℕ) : (staircase a).colLen k = a - k := by
  rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen]

theorem staircase_rows (a : ℕ) : (staircase a).colLen 0 = a := by simp

def rowEquiv (a : ℕ) : Row (staircase a) ≃ Fin a := finCongr (staircase_rows a)

theorem row_lengths (a : ℕ) (i : Row (staircase a)) :
    lengths (staircase a) i = uniformLengths 1 a (rowEquiv a i) := by
  simp [lengths, uniformLengths, rowEquiv, staircase_rowLen]

variable (K : Type*) [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem hasPartitionModel_iff (f : Module.End K V) (a : ℕ) :
    HasPartitionModel K f (staircase a) ↔ HasStringModel K f (uniformLengths 1 a) := by
  constructor
  · intro h
    apply JordanStringReindexR3.model_reindex K (lengths (staircase a))
      (uniformLengths 1 a) (rowEquiv a).symm _ f h
    intro i
    simpa using (row_lengths a ((rowEquiv a).symm i)).symm
  · intro h
    exact JordanStringReindexR3.model_reindex K (uniformLengths 1 a)
      (lengths (staircase a)) (rowEquiv a) (row_lengths a) f h

theorem source_shift_model (a : ℕ) :
    HasPartitionModel K (shiftOperator (uniformLengths 1 a) K).mulVecLin (staircase a) :=
  (hasPartitionModel_iff K _ a).mpr (actual_shift_model K _)

theorem source_model_unique (f : Module.End K V) (a : ℕ)
    (h : HasStringModel K f (uniformLengths 1 a))
    (μ : YoungDiagram) (hμ : HasPartitionModel K f μ) : μ = staircase a :=
  model_unique K f μ (staircase a) hμ ((hasPartitionModel_iff K f a).mpr h)

theorem source_kernel_increment (f : Module.End K V) (a : ℕ)
    (h : HasStringModel K f (uniformLengths 1 a)) (k : ℕ) :
    Module.finrank K (LinearMap.ker (f ^ (k + 1))) =
      Module.finrank K (LinearMap.ker (f ^ k)) + (a - k) := by
  simpa only [staircase_colLen] using
    model_kernel_increment K f (staircase a) ((hasPartitionModel_iff K f a).mpr h) k

theorem source_partitionOfModel (f : Module.End K V) (a : ℕ)
    (h : HasStringModel K f (uniformLengths 1 a))
    (hex : ∃ μ, HasPartitionModel K f μ) : partitionOfModel K f hex = staircase a :=
  partitionOfModel_eq K f hex (staircase a) ((hasPartitionModel_iff K f a).mpr h)

end Feit.StaircasePartitionModelR3
