import Feit.YoungDiagramOneBoxBranchingR6

/-! Two successive literal one-letter coefficients are the sum over actual
ordered corner-removal paths. A removable domino has exactly one such path.
This is polynomial branching, without a character or induction premise. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.YoungDiagramTwoBoxBranchingR6
open YoungDiagramOneBoxBranchingR6 YoungDiagramDominoPathsR6
open YoungDiagramRemovableDominoR6 StaircaseYoungDiagramsR2
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 Polynomial

theorem exists_deleteCorner (Λ μ : YoungDiagram) (hsub : μ≤Λ)
    (hcard : removed Λ μ=1) : ∃i : Corner Λ, deleteCorner Λ i=μ := by
  obtain ⟨⟨r,c⟩,hd⟩ := Finset.card_eq_one.mp hcard
  have hm : (r,c)∈Λ ∧ (r,c)∉μ :=
    Finset.mem_sdiff.mp (show (r,c)∈Λ.cells \ μ.cells by rw [hd]; simp)
  have hrow : Λ.rowLen r=c+1 := by
    have hlow := YoungDiagram.mem_iff_lt_rowLen.mp hm.1
    have hhigh : ¬c+1<Λ.rowLen r := by
      intro h
      have hh : (r,c+1)∈Λ.cells \ μ.cells := Finset.mem_sdiff.mpr
        ⟨YoungDiagram.mem_iff_lt_rowLen.mpr h,
          fun hx => hm.2 (μ.up_left_mem le_rfl (Nat.le_succ c) hx)⟩
      rw [hd,Finset.mem_singleton] at hh
      have he := (Prod.mk.inj hh).2
      omega
    omega
  have hnext : Λ.rowLen (r+1)≤c := by
    by_contra! h
    have hh : (r+1,c)∈Λ.cells \ μ.cells := Finset.mem_sdiff.mpr
      ⟨YoungDiagram.mem_iff_lt_rowLen.mpr h,
        fun hx => hm.2 (μ.up_left_mem (Nat.le_succ r) le_rfl hx)⟩
    rw [hd,Finset.mem_singleton] at hh
    have he := (Prod.mk.inj hh).1
    omega
  have hr : r<Λ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (Λ.up_left_mem le_rfl (Nat.zero_le c) hm.1)
  let i : Corner Λ := ⟨⟨r,hr⟩,by change Λ.rowLen (r+1)<Λ.rowLen r; omega⟩
  refine ⟨i,?_⟩
  have he : Λ.cells \ (deleteCorner Λ i).cells=Λ.cells \ μ.cells := by
    rw [deleteCorner_sdiff,hd]
    change {(r,Λ.rowLen r-1)}={(r,c)}
    rw [hrow]
    simp
  apply SetLike.ext
  intro x
  have hh := Finset.ext_iff.mp he x
  simp only [Finset.mem_sdiff,YoungDiagram.mem_cells] at hh
  have h₁ := deleteCorner_le Λ i
  constructor
  · intro hx
    by_contra hn
    exact (hh.mpr ⟨h₁ hx,hn⟩).2 hx
  · intro hx
    by_contra hn
    exact (hh.mp ⟨hsub hx,hn⟩).2 hx

def Paths (Λ : YoungDiagram) := Σi : Corner Λ, Corner (deleteCorner Λ i)

instance (Λ : YoungDiagram) : Fintype (Paths Λ) :=
  inferInstanceAs (Fintype (Σi : Corner Λ, Corner (deleteCorner Λ i)))
instance (Λ : YoungDiagram) : DecidableEq (Paths Λ) := Classical.decEq _

def terminal (Λ : YoungDiagram) (p : Paths Λ) : YoungDiagram :=
  deleteCorner (deleteCorner Λ p.1) p.2

theorem path_oneBoxPath (Λ : YoungDiagram) (p : Paths Λ) :
    OneBoxPath Λ (terminal Λ p) (deleteCorner Λ p.1) :=
  ⟨deleteCorner_le _ _,deleteCorner_le _ _,deleteCorner_removed _ _,deleteCorner_removed _ _⟩

theorem terminal_card (Λ : YoungDiagram) (p : Paths Λ) :
    (terminal Λ p).card+2=Λ.card := by
  have h₁ := card_add_removed (deleteCorner_le Λ p.1)
  have h₂ := card_add_removed (deleteCorner_le (deleteCorner Λ p.1) p.2)
  rw [deleteCorner_removed] at h₁ h₂
  change (terminal Λ p).card+1=(deleteCorner Λ p.1).card at h₂
  omega

theorem exists_unique_path_domino {Λ μ : YoungDiagram} (h : RemovableDomino Λ μ) :
    ∃!p : Paths Λ, terminal Λ p=μ := by
  obtain ⟨ν,hν,huniq⟩ := unique_oneBoxPath h
  obtain ⟨i,hi⟩ := exists_deleteCorner Λ ν hν.2.1 hν.2.2.1
  have hlow : μ≤deleteCorner Λ i := by simpa only [hi] using hν.1
  have hone : removed (deleteCorner Λ i) μ=1 := by simpa only [hi] using hν.2.2.2
  obtain ⟨j,hj⟩ := exists_deleteCorner (deleteCorner Λ i) μ hlow hone
  refine ⟨⟨i,j⟩,hj,?_⟩
  rintro ⟨i',j'⟩ hp
  have hmid : deleteCorner Λ i'=ν :=
    huniq _ (by simpa only [hp] using path_oneBoxPath Λ ⟨i',j'⟩)
  have hii : i'=i := deleteCorner_injective Λ (hmid.trans hi.symm)
  subst i'
  have hjj : j'=j := deleteCorner_injective (deleteCorner Λ i) (hp.trans hj.symm)
  subst j'
  rfl

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem diagram_twobox (P : ℕ→A) (Λ : YoungDiagram) :
    ((diagramExpression (oneLetter (oneLetter P)) Λ).coeff 1).coeff 1=
      ∑ p : Paths Λ, diagramExpression P (terminal Λ p) := by
  rw [diagram_onebox,finsetSum_coeff]
  simp_rw [diagram_onebox]
  exact (Fintype.sum_sigma (fun p : Paths Λ => diagramExpression P (terminal Λ p))).symm

end Feit.YoungDiagramTwoBoxBranchingR6
