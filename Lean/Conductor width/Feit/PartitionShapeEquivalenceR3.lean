import Feit.PartitionJordanStringsR3
import Feit.FiniteHomogeneousSymmetricR3
import Feit.FiniteSchurPaddingR3

/-! Canonical finite padded-row coordinates for actual Young diagrams. The
shape type is the existing homogeneous-symmetric-polynomial index. The maps
below use literal row lengths and `YoungDiagram.ofRowLens`; no label bijection
or classification theorem is supplied as data. Every size-d diagram fits in
d rows, including the empty diagram when d=0. -/

noncomputable section
open scoped BigOperators
namespace Feit.PartitionShapeEquivalenceR3
open PartitionJordanStringsR3 FiniteHomogeneousSymmetricR3

theorem rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem colLen_le_card (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Zero rows may be retained in the finite coordinate index: their `Fin 0`
fibres contain no cells. -/
def paddedCellsEquiv (μ : YoungDiagram) (n : ℕ) (hheight : μ.colLen 0 ≤ n) :
    (Σ i : Fin n, Fin (μ.rowLen i.val)) ≃ ↥μ.cells where
  toFun x := ⟨(x.1.val, x.2.val), YoungDiagram.mem_iff_lt_rowLen.mpr x.2.isLt⟩
  invFun x := ⟨⟨x.val.1, lt_of_lt_of_le
    (YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem le_rfl (Nat.zero_le _) x.property)) hheight⟩,
    ⟨x.val.2, YoungDiagram.mem_iff_lt_rowLen.mp x.property⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

theorem sum_padded_rows (μ : YoungDiagram) (n : ℕ) (hheight : μ.colLen 0 ≤ n) :
    (∑ i : Fin n, μ.rowLen i.val) = μ.card := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_congr (paddedCellsEquiv μ n hheight)

def BoundedPartitions (n d : ℕ) := {μ : PartitionOf d // μ.val.colLen 0 ≤ n}

variable {n d : ℕ}

def diagram (μ : Shapes n d) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn (rows μ)) (rows_antitone μ).sortedGE_ofFn

theorem diagram_rowLen_fin (μ : Shapes n d) (i : Fin n) :
    (diagram μ).rowLen i.val = rows μ i := by
  have h := YoungDiagram.rowLen_ofRowLens
    (w := List.ofFn (rows μ)) (hw := (rows_antitone μ).sortedGE_ofFn)
    ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  simpa [diagram] using h

theorem diagram_height_le (μ : Shapes n d) : (diagram μ).colLen 0 ≤ n := by
  by_contra h
  have hc : (n, 0) ∈ diagram μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  obtain ⟨hn, _⟩ := YoungDiagram.mem_ofRowLens.mp hc
  simp only [List.length_ofFn, Nat.lt_irrefl] at hn

theorem diagram_rowLen (μ : Shapes n d) (i : ℕ) :
    (diagram μ).rowLen i = if h : i < n then rows μ ⟨i,h⟩ else 0 := by
  split_ifs with hi
  · exact diagram_rowLen_fin μ ⟨i,hi⟩
  · exact FiniteSchurPaddingR3.rowLen_eq_zero_of_length_le _ _
      ((diagram_height_le μ).trans (by omega))

theorem diagram_card (μ : Shapes n d) : (diagram μ).card = d := by
  rw [← sum_padded_rows (diagram μ) n (diagram_height_le μ)]
  simpa only [diagram_rowLen_fin] using sum_rows μ

def toBounded (μ : Shapes n d) : BoundedPartitions n d :=
  ⟨⟨diagram μ, diagram_card μ⟩, diagram_height_le μ⟩

def ofBounded (μ : BoundedPartitions n d) : Shapes n d :=
  ⟨fun i => ⟨μ.val.val.rowLen i.val, by
      have h := rowLen_le_card μ.val.val i.val
      rw [μ.val.property] at h
      omega⟩,
    (fun i j hij => μ.val.val.rowLen_anti i.val j.val hij),
    (sum_padded_rows μ.val.val n μ.property).trans μ.val.property⟩

@[simp] theorem rows_ofBounded (μ : BoundedPartitions n d) (i : Fin n) :
    rows (ofBounded μ) i = μ.val.val.rowLen i.val := rfl

theorem ofBounded_toBounded (μ : Shapes n d) : ofBounded (toBounded μ) = μ := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact diagram_rowLen_fin μ i

theorem toBounded_ofBounded (μ : BoundedPartitions n d) : toBounded (ofBounded μ) = μ := by
  apply Subtype.ext
  apply Subtype.ext
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  change j < (diagram (ofBounded μ)).rowLen i ↔ j < μ.val.val.rowLen i
  rw [diagram_rowLen]
  split_ifs with hi
  · rfl
  · rw [FiniteSchurPaddingR3.rowLen_eq_zero_of_length_le μ.val.val i
      (μ.property.trans (by omega))]

/-- The canonical equivalence between padded tuples and actual diagrams of
the prescribed height bound. -/
def boundedEquiv (n d : ℕ) : Shapes n d ≃ BoundedPartitions n d where
  toFun := toBounded
  invFun := ofBounded
  left_inv := ofBounded_toBounded
  right_inv := toBounded_ofBounded

instance (n d : ℕ) : Fintype (BoundedPartitions n d) :=
  Fintype.ofEquiv (Shapes n d) (boundedEquiv n d)

/-- Any row bound at least the total size accommodates every partition. -/
def allEquiv (n d : ℕ) (hd : d ≤ n) : Shapes n d ≃ PartitionOf d where
  toFun μ := (toBounded μ).val
  invFun μ := ofBounded ⟨μ, (colLen_le_card μ.val 0).trans (μ.property.le.trans hd)⟩
  left_inv μ := ofBounded_toBounded μ
  right_inv μ := congrArg Subtype.val
    (toBounded_ofBounded ⟨μ, (colLen_le_card μ.val 0).trans (μ.property.le.trans hd)⟩)

def partitionEquiv (d : ℕ) : Shapes d d ≃ PartitionOf d := allEquiv d d le_rfl

instance (d : ℕ) : Fintype (PartitionOf d) :=
  Fintype.ofEquiv (Shapes d d) (partitionEquiv d)

@[simp] theorem allEquiv_diagram (hd : d ≤ n) (μ : Shapes n d) :
    (allEquiv n d hd μ).val = diagram μ := rfl

@[simp] theorem allEquiv_symm_rows (hd : d ≤ n) (μ : PartitionOf d) (i : Fin n) :
    rows ((allEquiv n d hd).symm μ) i = μ.val.rowLen i.val := rfl

@[simp] theorem partitionEquiv_symm_rows (μ : PartitionOf d) (i : Fin d) :
    rows ((partitionEquiv d).symm μ) i = μ.val.rowLen i.val := rfl

theorem card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  simp [YoungDiagram.card, YoungDiagram.transpose, Equiv.finsetCongr_apply]

/-- Transposition is literal swapping of Young-diagram cells. -/
def partitionTranspose (μ : PartitionOf d) : PartitionOf d :=
  ⟨μ.val.transpose, (card_transpose μ.val).trans μ.property⟩

@[simp] theorem partitionTranspose_val (μ : PartitionOf d) :
    (partitionTranspose μ).val = μ.val.transpose := rfl

@[simp] theorem partitionTranspose_involutive (μ : PartitionOf d) :
    partitionTranspose (partitionTranspose μ) = μ := by
  apply Subtype.ext
  exact YoungDiagram.transpose_transpose μ.val

def shapeTranspose (μ : Shapes d d) : Shapes d d :=
  (partitionEquiv d).symm (partitionTranspose (partitionEquiv d μ))

@[simp] theorem diagram_shapeTranspose (μ : Shapes d d) :
    diagram (shapeTranspose μ) = (diagram μ).transpose :=
  congrArg Subtype.val ((partitionEquiv d).apply_symm_apply _)

theorem rows_shapeTranspose (μ : Shapes d d) (i : Fin d) :
    rows (shapeTranspose μ) i = (diagram μ).colLen i.val := by
  change (diagram μ).transpose.rowLen i.val = _
  exact YoungDiagram.rowLen_transpose _ _

theorem shapeTranspose_involutive (μ : Shapes d d) :
    shapeTranspose (shapeTranspose μ) = μ := by
  apply (partitionEquiv d).injective
  simp only [shapeTranspose, Equiv.apply_symm_apply, partitionTranspose_involutive]

theorem size_zero_diagram (μ : PartitionOf 0) : μ.val = ⊥ := by
  apply YoungDiagram.ext
  exact Finset.card_eq_zero.mp μ.property

end Feit.PartitionShapeEquivalenceR3
