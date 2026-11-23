import Feit.StaircaseFullRowExpansionR6
import Feit.WeightedStaircaseAllocationR6

/-! Every subset of the outer staircase corners gives a literal contained
Young diagram. These are the actual diagrams in the full one-letter row
expansion, with the exponent equal to the number of removed cells. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircaseSubsetDiagramsR6
open StaircaseYoungDiagramsR2 StaircaseFullRowExpansionR6
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 Polynomial

def cornerCells (a : ℕ) (s : Finset (Fin a)) : Finset (ℕ × ℕ) :=
  s.image fun i => (i.val,a-1-i.val)

theorem cornerCells_subset (a : ℕ) (s : Finset (Fin a)) :
    cornerCells a s ⊆ (staircase a).cells := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  rw [YoungDiagram.mem_cells, mem_staircase]
  have := i.isLt
  omega

def stripDiagram (a : ℕ) (s : Finset (Fin a)) : YoungDiagram where
  cells := (staircase a).cells \ cornerCells a s
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨hxi, hyj⟩ h
    change (i,j) ∈ (staircase a).cells \ cornerCells a s at h
    change (x,y) ∈ (staircase a).cells \ cornerCells a s
    obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp h
    have hb := (mem_staircase a i j).mp hc
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_staircase a x y).mpr (by omega), ?_⟩
    intro hd
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hd
    apply hn
    apply Finset.mem_image.mpr
    refine ⟨t, ht, ?_⟩
    simp only [Prod.mk.injEq] at he ⊢
    have := t.isLt
    omega

theorem mem_stripDiagram (a : ℕ) (s : Finset (Fin a)) (i j : ℕ) :
    (i,j) ∈ stripDiagram a s ↔ i+j<a ∧
      ∀ t ∈ s, (i,j) ≠ (t.val,a-1-t.val) := by
  change (i,j) ∈ (staircase a).cells \ cornerCells a s ↔ _
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_staircase, cornerCells,
    Finset.mem_image, not_exists, not_and]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨h, fun t ht he => hn t ht he.symm⟩
  · rintro ⟨h, hn⟩
    exact ⟨h, fun t ht he => hn t ht he.symm⟩

theorem stripDiagram_le (a : ℕ) (s : Finset (Fin a)) :
    stripDiagram a s ≤ staircase a := by
  exact Finset.sdiff_subset

theorem stripDiagram_rowLen (a : ℕ) (s : Finset (Fin a)) (i : Fin a) :
    (stripDiagram a s).rowLen i.val = stripRows a s i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_stripDiagram]
  unfold stripRows
  by_cases hi : i∈s
  · rw [if_pos hi]
    constructor
    · rintro ⟨hb, hn⟩
      have hc := hn i hi
      simp only [ne_eq, Prod.mk.injEq, true_and] at hc
      have := i.isLt
      omega
    · intro hj
      refine ⟨by have := i.isLt; omega, ?_⟩
      intro t _ he
      have hv := (Prod.mk.inj he).1
      have hti : t=i := Fin.ext hv.symm
      subst t
      have hc := (Prod.mk.inj he).2
      have := i.isLt
      omega
  · rw [if_neg hi, Nat.sub_zero]
    constructor
    · rintro ⟨hb, _⟩
      omega
    · intro hj
      refine ⟨by have := i.isLt; omega, ?_⟩
      intro t ht he
      have hti : t=i := Fin.ext (Prod.mk.inj he).1.symm
      exact hi (hti ▸ ht)

theorem stripDiagram_height_le (a : ℕ) (s : Finset (Fin a)) :
    (stripDiagram a s).colLen 0 ≤ a := by
  by_contra! h
  have hm := YoungDiagram.mem_iff_lt_colLen.mpr h
  have hb := (mem_staircase a a 0).mp (stripDiagram_le a s hm)
  omega

theorem stripDiagram_sdiff (a : ℕ) (s : Finset (Fin a)) :
    (staircase a).cells \ (stripDiagram a s).cells = cornerCells a s := by
  change (staircase a).cells \ ((staircase a).cells \ cornerCells a s) = _
  ext c
  simp only [Finset.mem_sdiff]
  have hs := cornerCells_subset a s (x := c)
  tauto

theorem removed_stripDiagram (a : ℕ) (s : Finset (Fin a)) :
    removed (staircase a) (stripDiagram a s) = s.card := by
  rw [removed, stripDiagram_sdiff, cornerCells]
  apply Finset.card_image_of_injective
  intro i j he
  exact Fin.ext (Prod.mk.inj he).1

theorem stripDiagram_vertical (a : ℕ) (s : Finset (Fin a)) :
    VerticalStrip (staircase a) (stripDiagram a s) := by
  refine ⟨stripDiagram_le a s, ?_⟩
  intro i j k hj hnj hk hnk
  have hj' : (i,j) ∈ cornerCells a s := by
    rw [← stripDiagram_sdiff]
    exact Finset.mem_sdiff.mpr ⟨hj,hnj⟩
  have hk' : (i,k) ∈ cornerCells a s := by
    rw [← stripDiagram_sdiff]
    exact Finset.mem_sdiff.mpr ⟨hk,hnk⟩
  obtain ⟨t,_,he⟩ := Finset.mem_image.mp hj'
  obtain ⟨u,_,hf⟩ := Finset.mem_image.mp hk'
  simp only [Prod.mk.injEq] at he hf
  omega

theorem stripDiagram_horizontal (a : ℕ) (s : Finset (Fin a)) :
    VerticalStrip (staircase a).transpose (stripDiagram a s).transpose := by
  refine ⟨YoungDiagram.transpose_mono (stripDiagram_le a s), ?_⟩
  intro j i k hi hni hk hnk
  have hi' : (i,j) ∈ cornerCells a s := by
    rw [← stripDiagram_sdiff]
    exact Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_transpose.mp hi,
      fun h => hni (YoungDiagram.mem_transpose.mpr h)⟩
  have hk' : (k,j) ∈ cornerCells a s := by
    rw [← stripDiagram_sdiff]
    exact Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_transpose.mp hk,
      fun h => hnk (YoungDiagram.mem_transpose.mpr h)⟩
  obtain ⟨t,_,he⟩ := Finset.mem_image.mp hi'
  obtain ⟨u,_,hf⟩ := Finset.mem_image.mp hk'
  simp only [Prod.mk.injEq] at he hf
  have := t.isLt
  have := u.isLt
  omega

theorem determinant_stripRows {A : Type*} [CommRing A] [Algebra ℚ A]
    (P : ℕ → A) (a : ℕ) (s : Finset (Fin a)) :
    determinant P (stripRows a s) = diagramExpression P (stripDiagram a s) := by
  rw [show stripRows a s = fun i : Fin a => (stripDiagram a s).rowLen i.val by
    funext i; exact (stripDiagram_rowLen a s i).symm]
  exact StaircaseOneBoxBranchingR6.determinant_padded_rows P _ a (stripDiagram_height_le a s)

theorem staircase_oneLetter_diagrams {A : Type*} [CommRing A] [Algebra ℚ A]
    (P : ℕ → A) (a : ℕ) :
    diagramExpression (oneLetter P) (staircase a) =
      ∑ s : Finset (Fin a), C (diagramExpression P (stripDiagram a s)) * X^s.card := by
  rw [staircase_oneLetter_full]
  simp only [determinant_stripRows]

end Feit.StaircaseSubsetDiagramsR6
