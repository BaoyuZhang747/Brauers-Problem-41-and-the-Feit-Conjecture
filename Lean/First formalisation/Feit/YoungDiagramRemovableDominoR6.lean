import Feit.StaircaseYoungDiagramsR2
import Feit.PartitionShapeEquivalenceR3

/-! Literal removable rim dominoes of finite Young diagrams. A nonstaircase
diagram has a two-cell horizontal or vertical skew diagram, and the lower
diagram is constructed by an actual lower-set cut. The staircase criterion
is proved from the row and column lengths, with no combinatorial input.
Source: marked_parabolic.tex 23--43. -/

noncomputable section
open scoped Classical
namespace Feit.YoungDiagramRemovableDominoR6
open StaircaseYoungDiagramsR2 PartitionShapeEquivalenceR3

/-- A literal adjacent two-cell skew diagram with a Young diagram below it. -/
def RemovableDomino (Λ μ : YoungDiagram) : Prop :=
  μ≤Λ ∧ ∃ i j, Λ.cells \ μ.cells={(i,j),(i,j+1)} ∨
    Λ.cells \ μ.cells={(i,j),(i+1,j)}

/-- Cut off a row suffix and the southeast cells above the same threshold. -/
def rowCut (Λ : YoungDiagram) (i t : ℕ) : YoungDiagram where
  cells := Λ.cells.filter (fun c => c.1 < i ∨ c.2+t < Λ.rowLen i)
  isLowerSet := by
    rintro ⟨r,c⟩ ⟨x,y⟩ ⟨hxr,hyc⟩ h
    simp only [Finset.mem_coe,Finset.mem_filter,YoungDiagram.mem_cells] at h ⊢
    refine ⟨Λ.up_left_mem hxr hyc h.1,?_⟩
    rcases h.2 with h|h
    · exact Or.inl (hxr.trans_lt h)
    · exact Or.inr ((Nat.add_le_add_right hyc t).trans_lt h)

theorem mem_rowCut (Λ : YoungDiagram) (i t r c : ℕ) :
    (r,c)∈rowCut Λ i t ↔ (r,c)∈Λ ∧ (r < i ∨ c+t < Λ.rowLen i) := by
  change (r,c)∈Λ.cells.filter _ ↔ _
  simp only [Finset.mem_filter,YoungDiagram.mem_cells]

theorem rowCut_le (Λ : YoungDiagram) (i t : ℕ) : rowCut Λ i t≤Λ :=
  Finset.filter_subset _ _

theorem rowCut_one_sdiff (Λ : YoungDiagram) (i : ℕ)
    (hgap : Λ.rowLen (i+1)+1≤Λ.rowLen i) :
    Λ.cells \ (rowCut Λ i 1).cells={(i,Λ.rowLen i-1)} := by
  ext ⟨r,c⟩
  simp only [Finset.mem_sdiff,YoungDiagram.mem_cells,mem_rowCut,Finset.mem_singleton,
    Prod.mk.injEq]
  simp only [YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨hc,hn⟩
    have hi : i≤r := by omega
    have hr : r=i := by
      by_contra he
      have hle := Λ.rowLen_anti (i+1) r (by omega)
      omega
    subst r
    constructor <;> omega
  · rintro ⟨rfl,hc⟩
    omega

theorem rowCut_two_sdiff (Λ : YoungDiagram) (i : ℕ)
    (hgap : Λ.rowLen (i+1)+2≤Λ.rowLen i) :
    Λ.cells \ (rowCut Λ i 2).cells={(i,Λ.rowLen i-2),(i,Λ.rowLen i-1)} := by
  ext ⟨r,c⟩
  simp only [Finset.mem_sdiff,YoungDiagram.mem_cells,mem_rowCut,Finset.mem_insert,
    Finset.mem_singleton,Prod.mk.injEq]
  simp only [YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨hc,hn⟩
    have hi : i≤r := by omega
    have hr : r=i := by
      by_contra he
      have hle := Λ.rowLen_anti (i+1) r (by omega)
      omega
    subst r
    omega
  · intro hc
    rcases hc with ⟨rfl,hc⟩|⟨rfl,hc⟩ <;> omega

theorem rowCut_domino (Λ : YoungDiagram) (i : ℕ)
    (hgap : Λ.rowLen (i+1)+2≤Λ.rowLen i) : RemovableDomino Λ (rowCut Λ i 2) := by
  refine ⟨rowCut_le Λ i 2,i,Λ.rowLen i-2,Or.inl ?_⟩
  have he : Λ.rowLen i-2+1=Λ.rowLen i-1 := by omega
  rw [he]
  exact rowCut_two_sdiff Λ i hgap

theorem RemovableDomino.transpose {Λ μ : YoungDiagram} (h : RemovableDomino Λ μ) :
    RemovableDomino Λ.transpose μ.transpose := by
  obtain ⟨hsub,i,j,hh|hv⟩ := h
  · refine ⟨YoungDiagram.transpose_mono hsub,j,i,Or.inr ?_⟩
    ext ⟨r,c⟩
    have he := Finset.ext_iff.mp hh (c,r)
    simpa only [Finset.mem_sdiff,YoungDiagram.mem_cells,YoungDiagram.mem_transpose,
      Prod.swap_prod_mk,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,and_comm] using he
  · refine ⟨YoungDiagram.transpose_mono hsub,j,i,Or.inl ?_⟩
    ext ⟨r,c⟩
    have he := Finset.ext_iff.mp hv (c,r)
    simpa only [Finset.mem_sdiff,YoungDiagram.mem_cells,YoungDiagram.mem_transpose,
      Prod.swap_prod_mk,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,and_comm] using he

theorem RemovableDomino.removed_eq_two {Λ μ : YoungDiagram} (h : RemovableDomino Λ μ) :
    removed Λ μ=2 := by
  obtain ⟨_,i,j,hh|hv⟩ := h
  · rw [removed,hh]
    apply Finset.card_pair
    simp
  · rw [removed,hv]
    apply Finset.card_pair
    simp

theorem RemovableDomino.card_add_two {Λ μ : YoungDiagram} (h : RemovableDomino Λ μ) :
    μ.card+2=Λ.card := by
  simpa only [h.removed_eq_two] using card_add_removed h.1

theorem staircase_of_no_gaps (Λ : YoungDiagram)
    (hrow : ∀i,Λ.rowLen i≤Λ.rowLen (i+1)+1)
    (hcol : ∀j,Λ.transpose.rowLen j≤Λ.transpose.rowLen (j+1)+1) :
    Λ=staircase (Λ.rowLen 0) := by
  have hstep (i : ℕ) : Λ.rowLen (i+1)=Λ.rowLen i-1 := by
    have hanti := Λ.rowLen_anti i (i+1) (by omega)
    have hnear := hrow i
    by_cases hp : 0<Λ.rowLen i
    · have hstrict : Λ.rowLen (i+1)<Λ.rowLen i := by
        by_contra he
        have heq : Λ.rowLen (i+1)=Λ.rowLen i := by omega
        have hmem : (i+1,Λ.rowLen i-1)∈Λ := by
          rw [YoungDiagram.mem_iff_lt_rowLen,heq]
          omega
        have hlow := YoungDiagram.mem_iff_lt_colLen.mp hmem
        have hupper : Λ.colLen (Λ.rowLen i) ≤ i := by
          by_contra hnot
          have hm : (i,Λ.rowLen i)∈Λ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
          have hh := YoungDiagram.mem_iff_lt_rowLen.mp hm
          omega
        have hh := hcol (Λ.rowLen i-1)
        rw [YoungDiagram.rowLen_transpose,YoungDiagram.rowLen_transpose,
          Nat.sub_add_cancel hp] at hh
        omega
      omega
    · omega
  have hrows (i : ℕ) : Λ.rowLen i=Λ.rowLen 0-i := by
    induction i with
    | zero => simp
    | succ i ih => rw [hstep,ih]; omega
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_rowLen,hrows,staircase_rowLen]

theorem exists_removable_domino_of_not_staircase (Λ : YoungDiagram)
    (hΛ : ∀a,Λ≠staircase a) : ∃μ,RemovableDomino Λ μ := by
  by_cases hr : ∃i,Λ.rowLen (i+1)+2≤Λ.rowLen i
  · obtain ⟨i,hi⟩ := hr
    exact ⟨rowCut Λ i 2,rowCut_domino Λ i hi⟩
  · by_cases hc : ∃j,Λ.transpose.rowLen (j+1)+2≤Λ.transpose.rowLen j
    · obtain ⟨j,hj⟩ := hc
      refine ⟨(rowCut Λ.transpose j 2).transpose,?_⟩
      simpa only [YoungDiagram.transpose_transpose] using (rowCut_domino Λ.transpose j hj).transpose
    · exact False.elim (hΛ (Λ.rowLen 0) (staircase_of_no_gaps Λ
        (fun i => by have hi : ¬Λ.rowLen (i+1)+2≤Λ.rowLen i := fun hi => hr ⟨i,hi⟩; omega)
        (fun j => by have hj : ¬Λ.transpose.rowLen (j+1)+2≤Λ.transpose.rowLen j := fun hj => hc ⟨j,hj⟩; omega)))

theorem exists_lower_domino_of_not_staircase (Λ : YoungDiagram)
    (hΛ : ∀a,Λ≠staircase a) : ∃μ,RemovableDomino Λ μ ∧ μ.card+2=Λ.card := by
  obtain ⟨μ,hμ⟩ := exists_removable_domino_of_not_staircase Λ hΛ
  exact ⟨μ,hμ,hμ.card_add_two⟩

end Feit.YoungDiagramRemovableDominoR6
