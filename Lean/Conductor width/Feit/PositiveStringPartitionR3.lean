import Feit.ActualPartitionModelR3
import Feit.JordanStringReindexR3
import Mathlib.Data.Fin.Tuple.Sort

/-! Sort a finite family of positive actual Jordan strings into a Young
diagram. An explicit permutation and coordinate intertwiner transport the
original model to the diagram's literal rows. No classification theorem is
used in this conversion. -/

noncomputable section
namespace Feit.PositiveStringPartitionR3
open PartitionJordanStringsR3 ActualPartitionModelR3

variable {r : ℕ} (lengths : Fin r → ℕ)

def permutation : Equiv.Perm (Fin r) :=
  Tuple.sort (fun i => OrderDual.toDual (lengths i))

def sortedLengths (i : Fin r) : ℕ := lengths (permutation lengths i)

theorem sortedLengths_antitone : Antitone (sortedLengths lengths) :=
  Tuple.monotone_sort (fun i => OrderDual.toDual (lengths i))

def diagram : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn (sortedLengths lengths))
    (sortedLengths_antitone lengths).sortedGE_ofFn

variable (hpos : ∀ i, 0 < lengths i)

include hpos

theorem diagram_row_count : (diagram lengths).colLen 0 = r := by
  have hp : ∀ x ∈ List.ofFn (sortedLengths lengths), 0 < x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hpos (permutation lengths i)
  have h := YoungDiagram.rowLens_length_ofRowLens
    (w := List.ofFn (sortedLengths lengths))
    (hw := (sortedLengths_antitone lengths).sortedGE_ofFn) hp
  simpa only [YoungDiagram.length_rowLens, List.length_ofFn, diagram] using h

def rowEquiv : Row (diagram lengths) ≃ Fin r :=
  (finCongr (diagram_row_count lengths hpos)).trans (permutation lengths)

theorem row_length (i : Row (diagram lengths)) :
    PartitionJordanStringsR3.lengths (diagram lengths) i = lengths (rowEquiv lengths hpos i) := by
  have hi : i.val < r := by simpa only [diagram_row_count lengths hpos] using i.isLt
  have h := YoungDiagram.rowLen_ofRowLens
    (w := List.ofFn (sortedLengths lengths))
    (hw := (sortedLengths_antitone lengths).sortedGE_ofFn)
    ⟨i.val, by simpa only [List.length_ofFn] using hi⟩
  change (diagram lengths).rowLen i.val = sortedLengths lengths (finCongr (diagram_row_count lengths hpos) i)
  have hcast : finCongr (diagram_row_count lengths hpos) i = (⟨i.val, hi⟩ : Fin r) := Fin.ext rfl
  rw [hcast]
  simpa [diagram] using h

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem hasPartitionModel (f : Module.End K V)
    (h : ActualJordanModelUniquenessR3.HasStringModel K f lengths) :
    HasPartitionModel K f (diagram lengths) :=
  JordanStringReindexR3.model_reindex K lengths
    (PartitionJordanStringsR3.lengths (diagram lengths)) (rowEquiv lengths hpos)
    (row_length lengths hpos) f h

theorem diagram_card (f : Module.End K V)
    (h : ActualJordanModelUniquenessR3.HasStringModel K f lengths) :
    (diagram lengths).card = Module.finrank K V :=
  model_card K f _ (hasPartitionModel lengths hpos K f h)

end Feit.PositiveStringPartitionR3
