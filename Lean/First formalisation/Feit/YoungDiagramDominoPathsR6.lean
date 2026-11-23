import Feit.YoungDiagramRemovableDominoR6

/-! A literal rim domino has exactly one intermediate Young diagram in its
two ordered single-box removals. Staircases admit no rim domino, completing
the combinatorial criterion used in the marked-parabolic construction.
No Harish--Chandra or representation-theoretic coefficient is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.YoungDiagramDominoPathsR6
open StaircaseYoungDiagramsR2 PartitionShapeEquivalenceR3
open YoungDiagramRemovableDominoR6

def OneBoxPath (Λ μ ν : YoungDiagram) : Prop :=
  μ≤ν ∧ ν≤Λ ∧ removed Λ ν=1 ∧ removed ν μ=1

theorem removed_transpose_of_le {Λ μ : YoungDiagram} (h : μ≤Λ) :
    removed Λ.transpose μ.transpose=removed Λ μ := by
  have h₁ := card_add_removed h
  have h₂ := card_add_removed (YoungDiagram.transpose_mono h)
  rw [card_transpose,card_transpose] at h₂
  omega

theorem OneBoxPath.transpose {Λ μ ν : YoungDiagram} (h : OneBoxPath Λ μ ν) :
    OneBoxPath Λ.transpose μ.transpose ν.transpose := by
  exact ⟨YoungDiagram.transpose_mono h.1,YoungDiagram.transpose_mono h.2.1,
    (removed_transpose_of_le h.2.1).trans h.2.2.1,
    (removed_transpose_of_le h.1).trans h.2.2.2⟩

def horizontalMiddle (Λ μ : YoungDiagram) (i j : ℕ)
    (hd : Λ.cells \ μ.cells={(i,j),(i,j+1)}) : YoungDiagram where
  cells := insert (i,j) μ.cells
  isLowerSet := by
    have ha : (i,j)∈Λ.cells \ μ.cells := by rw [hd]; simp
    rintro ⟨r,c⟩ ⟨x,y⟩ ⟨hxr,hyc⟩ h
    simp only [Finset.mem_coe,Finset.mem_insert,YoungDiagram.mem_cells,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩|h
    · by_cases hm : (x,y)∈μ
      · exact Or.inr hm
      · have hx : (x,y)∈Λ.cells \ μ.cells :=
          Finset.mem_sdiff.mpr ⟨Λ.up_left_mem hxr hyc (Finset.mem_sdiff.mp ha).1,hm⟩
        rw [hd] at hx
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hx
        exact Or.inl (by omega)
    · exact Or.inr (μ.up_left_mem hxr hyc h)

theorem mem_horizontalMiddle (Λ μ : YoungDiagram) (i j r c : ℕ)
    (hd : Λ.cells \ μ.cells={(i,j),(i,j+1)}) :
    (r,c)∈horizontalMiddle Λ μ i j hd ↔ (r,c)=(i,j) ∨ (r,c)∈μ := by
  change (r,c)∈insert (i,j) μ.cells ↔ _
  simp only [Finset.mem_insert,YoungDiagram.mem_cells]

theorem horizontalMiddle_upper_sdiff (Λ μ : YoungDiagram) (i j : ℕ)
    (hd : Λ.cells \ μ.cells={(i,j),(i,j+1)}) :
    Λ.cells \ (horizontalMiddle Λ μ i j hd).cells={(i,j+1)} := by
  ext ⟨r,c⟩
  have he := Finset.ext_iff.mp hd (r,c)
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
    YoungDiagram.mem_cells,Prod.mk.injEq] at he
  simp only [Finset.mem_sdiff,YoungDiagram.mem_cells,mem_horizontalMiddle,
    Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨hΛ,hn⟩
    have hμ : (r,c)∉μ := fun hm => hn (Or.inr hm)
    rcases he.mp ⟨hΛ,hμ⟩ with hl|hr
    · exact False.elim (hn (Or.inl hl))
    · exact hr
  · rintro ⟨rfl,rfl⟩
    have hh := he.mpr (Or.inr ⟨rfl,rfl⟩)
    refine ⟨hh.1,?_⟩
    rintro (hl|hm)
    · omega
    · exact hh.2 hm

theorem horizontalMiddle_lower_sdiff (Λ μ : YoungDiagram) (i j : ℕ)
    (hd : Λ.cells \ μ.cells={(i,j),(i,j+1)}) :
    (horizontalMiddle Λ μ i j hd).cells \ μ.cells={(i,j)} := by
  have ha : (i,j)∉μ := (Finset.mem_sdiff.mp (show (i,j)∈Λ.cells \ μ.cells by rw [hd]; simp)).2
  ext ⟨r,c⟩
  simp only [Finset.mem_sdiff,YoungDiagram.mem_cells,mem_horizontalMiddle,Finset.mem_singleton]
  constructor
  · rintro ⟨he|hm,hn⟩
    · exact he
    · exact False.elim (hn hm)
  · intro he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact ⟨Or.inl rfl,ha⟩

theorem horizontalMiddle_path (Λ μ : YoungDiagram) (i j : ℕ) (hsub : μ≤Λ)
    (hd : Λ.cells \ μ.cells={(i,j),(i,j+1)}) :
    OneBoxPath Λ μ (horizontalMiddle Λ μ i j hd) := by
  have ha : (i,j)∈Λ := (Finset.mem_sdiff.mp (show (i,j)∈Λ.cells \ μ.cells by rw [hd]; simp)).1
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc
    exact Finset.mem_insert.mpr (Or.inr hc)
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact ha
    · exact hsub hc
  · rw [removed,horizontalMiddle_upper_sdiff,Finset.card_singleton]
  · rw [removed,horizontalMiddle_lower_sdiff,Finset.card_singleton]

theorem horizontal_path_unique (Λ μ : YoungDiagram) (i j : ℕ) (hsub : μ≤Λ)
    (hd : Λ.cells \ μ.cells={(i,j),(i,j+1)}) : ∃!ν,OneBoxPath Λ μ ν := by
  refine ⟨horizontalMiddle Λ μ i j hd,horizontalMiddle_path Λ μ i j hsub hd,?_⟩
  intro ν hν
  have ha : (i,j)∈Λ.cells \ μ.cells := by rw [hd]; simp
  have hb : (i,j+1)∈Λ.cells \ μ.cells := by rw [hd]; simp
  have hleft : (i,j)∈ν := by
    by_contra hnot
    have hright : (i,j+1)∉ν := fun h => hnot (ν.up_left_mem le_rfl (Nat.le_succ j) h)
    have hp : {(i,j),(i,j+1)}⊆Λ.cells \ ν.cells := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,hnot⟩
      · have he := Finset.mem_singleton.mp hc
        subst c
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1,hright⟩
    have hh := Finset.card_le_card hp
    have hpair : ({(i,j),(i,j+1)} : Finset (ℕ×ℕ)).card=2 := Finset.card_pair (by simp)
    have hcard : (Λ.cells \ ν.cells).card=1 := hν.2.2.1
    rw [hpair,hcard] at hh
    omega
  have hright : (i,j+1)∉ν := by
    intro hbν
    have he : ν=Λ := le_antisymm hν.2.1 (by
      intro c hc
      by_cases hm : c∈μ
      · exact hν.1 hm
      · have hh : c∈Λ.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨hc,hm⟩
        rw [hd] at hh
        rcases Finset.mem_insert.mp hh with rfl|hh
        · exact hleft
        · simpa only [Finset.mem_singleton.mp hh] using hbν)
    have hz : removed Λ ν=0 := by rw [he,removed,Finset.sdiff_self,Finset.card_empty]
    have hone := hν.2.2.1
    omega
  apply SetLike.ext
  rintro ⟨r,c⟩
  rw [mem_horizontalMiddle]
  constructor
  · intro hx
    by_cases hm : (r,c)∈μ
    · exact Or.inr hm
    · have hh : (r,c)∈Λ.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨hν.2.1 hx,hm⟩
      rw [hd] at hh
      rcases Finset.mem_insert.mp hh with he|he
      · exact Or.inl he
      · exact False.elim (hright ((Finset.mem_singleton.mp he) ▸ hx))
  · rintro (he|hm)
    · exact he ▸ hleft
    · exact hν.1 hm

theorem unique_oneBoxPath {Λ μ : YoungDiagram} (h : RemovableDomino Λ μ) :
    ∃!ν,OneBoxPath Λ μ ν := by
  obtain ⟨hsub,i,j,hh|hv⟩ := h
  · exact horizontal_path_unique Λ μ i j hsub hh
  · have hd : Λ.transpose.cells \ μ.transpose.cells={(j,i),(j,i+1)} := by
      ext ⟨r,c⟩
      have he := Finset.ext_iff.mp hv (c,r)
      simpa only [Finset.mem_sdiff,YoungDiagram.mem_cells,YoungDiagram.mem_transpose,
        Prod.swap_prod_mk,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,and_comm] using he
    obtain ⟨ν,hν,huniq⟩ := horizontal_path_unique Λ.transpose μ.transpose j i
      (YoungDiagram.transpose_mono hsub) hd
    refine ⟨ν.transpose,?_,?_⟩
    · simpa only [YoungDiagram.transpose_transpose] using hν.transpose
    · intro τ hτ
      have he := congrArg YoungDiagram.transpose (huniq τ.transpose hτ.transpose)
      simpa only [YoungDiagram.transpose_transpose] using he

theorem no_removable_domino_staircase (a : ℕ) : ¬∃μ,RemovableDomino (staircase a) μ := by
  rintro ⟨μ,_,i,j,hh|hv⟩
  · have hl : (i,j)∈(staircase a).cells \ μ.cells := by rw [hh]; simp
    have hr : (i,j+1)∈(staircase a).cells \ μ.cells := by rw [hh]; simp
    have hbound := (mem_staircase a i (j+1)).mp (Finset.mem_sdiff.mp hr).1
    have hn : (i+1,j)∈μ := by
      by_contra hn
      have hm : (i+1,j)∈(staircase a).cells \ μ.cells :=
        Finset.mem_sdiff.mpr ⟨(mem_staircase a (i+1) j).mpr (by omega),hn⟩
      rw [hh] at hm
      simp at hm
    exact (Finset.mem_sdiff.mp hl).2 (μ.up_left_mem (Nat.le_succ i) le_rfl hn)
  · have hl : (i,j)∈(staircase a).cells \ μ.cells := by rw [hv]; simp
    have hr : (i+1,j)∈(staircase a).cells \ μ.cells := by rw [hv]; simp
    have hbound := (mem_staircase a (i+1) j).mp (Finset.mem_sdiff.mp hr).1
    have hn : (i,j+1)∈μ := by
      by_contra hn
      have hm : (i,j+1)∈(staircase a).cells \ μ.cells :=
        Finset.mem_sdiff.mpr ⟨(mem_staircase a i (j+1)).mpr (by omega),hn⟩
      rw [hv] at hm
      simp at hm
    exact (Finset.mem_sdiff.mp hl).2 (μ.up_left_mem le_rfl (Nat.le_succ j) hn)

theorem no_domino_iff_staircase (Λ : YoungDiagram) :
    (¬∃μ,RemovableDomino Λ μ) ↔ ∃a,Λ=staircase a := by
  constructor
  · intro h
    by_contra hn
    apply h
    exact exists_removable_domino_of_not_staircase Λ (by simpa only [not_exists] using hn)
  · rintro ⟨a,rfl⟩
    exact no_removable_domino_staircase a

end Feit.YoungDiagramDominoPathsR6
