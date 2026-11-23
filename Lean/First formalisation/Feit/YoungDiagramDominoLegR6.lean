import Feit.YoungDiagramRemovableDominoR6

/-! The literal leg length of a removable two-hook is its number of occupied
rows minus one. Horizontal and vertical dominoes have legs zero and one;
transposition interchanges them. No character or hook-rule input is used. -/

noncomputable section
open scoped Classical
namespace Feit.YoungDiagramDominoLegR6
open YoungDiagramRemovableDominoR6

def leg (Λ μ : YoungDiagram) : ℕ :=
  ((Λ.cells \ μ.cells).image Prod.fst).card-1

theorem leg_horizontal (Λ μ : YoungDiagram) (i j : ℕ)
    (h : Λ.cells \ μ.cells={(i,j),(i,j+1)}) : leg Λ μ=0 := by
  simp [leg,h]

theorem leg_vertical (Λ μ : YoungDiagram) (i j : ℕ)
    (h : Λ.cells \ μ.cells={(i,j),(i+1,j)}) : leg Λ μ=1 := by
  simp [leg,h]

theorem transpose_horizontal (Λ μ : YoungDiagram) (i j : ℕ)
    (h : Λ.cells \ μ.cells={(i,j),(i,j+1)}) :
    Λ.transpose.cells \ μ.transpose.cells={(j,i),(j+1,i)} := by
  ext ⟨r,c⟩
  have he := Finset.ext_iff.mp h (c,r)
  simpa only [Finset.mem_sdiff,YoungDiagram.mem_cells,YoungDiagram.mem_transpose,
    Prod.swap_prod_mk,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,and_comm] using he

theorem transpose_vertical (Λ μ : YoungDiagram) (i j : ℕ)
    (h : Λ.cells \ μ.cells={(i,j),(i+1,j)}) :
    Λ.transpose.cells \ μ.transpose.cells={(j,i),(j,i+1)} := by
  ext ⟨r,c⟩
  have he := Finset.ext_iff.mp h (c,r)
  simpa only [Finset.mem_sdiff,YoungDiagram.mem_cells,YoungDiagram.mem_transpose,
    Prod.swap_prod_mk,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,and_comm] using he

theorem leg_cases {Λ μ : YoungDiagram} (h : RemovableDomino Λ μ) :
    leg Λ μ=0 ∨ leg Λ μ=1 := by
  obtain ⟨_,i,j,hh|hv⟩ := h
  · exact Or.inl (leg_horizontal Λ μ i j hh)
  · exact Or.inr (leg_vertical Λ μ i j hv)

theorem leg_transpose_add {Λ μ : YoungDiagram} (h : RemovableDomino Λ μ) :
    leg Λ.transpose μ.transpose+leg Λ μ=1 := by
  obtain ⟨_,i,j,hh|hv⟩ := h
  · rw [leg_horizontal Λ μ i j hh,
      leg_vertical _ _ j i (transpose_horizontal Λ μ i j hh)]
  · rw [leg_vertical Λ μ i j hv,
      leg_horizontal _ _ j i (transpose_vertical Λ μ i j hv)]

theorem sign_transpose (R : Type*) [Ring R] {Λ μ : YoungDiagram}
    (h : RemovableDomino Λ μ) :
    (-1:R)^leg Λ.transpose μ.transpose = -((-1:R)^leg Λ μ) := by
  have he := leg_transpose_add h
  rcases leg_cases h with hz|ho
  · have ht : leg Λ.transpose μ.transpose=1 := by omega
    simp [hz,ht]
  · have ht : leg Λ.transpose μ.transpose=0 := by omega
    simp [ho,ht]

theorem sign_sq (R : Type*) [Ring R] {Λ μ : YoungDiagram} :
    ((-1:R)^leg Λ μ)^2=1 := by
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  simp

end Feit.YoungDiagramDominoLegR6
