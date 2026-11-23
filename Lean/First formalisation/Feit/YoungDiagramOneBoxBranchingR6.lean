import Feit.YoungDiagramDominoPathsR6
import Feit.StaircaseOneBoxBranchingR6

/-! One-letter branching of the literal Newton Jacobi--Trudi determinant for
an arbitrary Young diagram. Valid row decrements are actual lower diagrams;
invalid decrements vanish by equality of adjacent determinant rows. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.YoungDiagramOneBoxBranchingR6
open YoungDiagramRemovableDominoR6 StaircaseYoungDiagramsR2
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 FiniteSchurOneBoxR6
open StaircaseOneBoxBranchingR6 Polynomial

def Corner (Λ : YoungDiagram) :=
  {i : Fin (Λ.colLen 0) // Λ.rowLen (i.val+1)<Λ.rowLen i.val}

instance (Λ : YoungDiagram) : Fintype (Corner Λ) :=
  inferInstanceAs (Fintype {i : Fin (Λ.colLen 0) // Λ.rowLen (i.val+1)<Λ.rowLen i.val})
instance (Λ : YoungDiagram) : DecidableEq (Corner Λ) := Classical.decEq _

def deleteCorner (Λ : YoungDiagram) (i : Corner Λ) : YoungDiagram :=
  rowCut Λ i.val.val 1

theorem deleteCorner_le (Λ : YoungDiagram) (i : Corner Λ) : deleteCorner Λ i≤Λ :=
  rowCut_le Λ _ _

theorem deleteCorner_sdiff (Λ : YoungDiagram) (i : Corner Λ) :
    Λ.cells \ (deleteCorner Λ i).cells={(i.val.val,Λ.rowLen i.val.val-1)} :=
  rowCut_one_sdiff Λ _ i.property

theorem deleteCorner_removed (Λ : YoungDiagram) (i : Corner Λ) :
    removed Λ (deleteCorner Λ i)=1 := by
  rw [removed,deleteCorner_sdiff,Finset.card_singleton]

theorem deleteCorner_rowLen (Λ : YoungDiagram) (i : Corner Λ) (r : ℕ) :
    (deleteCorner Λ i).rowLen r=
      if r=i.val.val then Λ.rowLen r-1 else Λ.rowLen r := by
  apply eq_of_forall_lt_iff
  intro c
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change (r,c)∈rowCut Λ i.val.val 1 ↔ _
  rw [mem_rowCut,YoungDiagram.mem_iff_lt_rowLen]
  have hg := i.property
  by_cases hr : r=i.val.val
  · subst r
    simp only [ite_true,lt_self_iff_false,false_or]
    omega
  · rw [if_neg hr]
    by_cases hri : r < i.val.val
    · simp [hri]
    · have hle := Λ.rowLen_anti (i.val.val+1) r (by omega)
      omega

theorem deleteCorner_height_le (Λ : YoungDiagram) (i : Corner Λ) :
    (deleteCorner Λ i).colLen 0≤Λ.colLen 0 := by
  by_contra! hn
  have hm : (Λ.colLen 0,0)∈deleteCorner Λ i := YoungDiagram.mem_iff_lt_colLen.mpr hn
  have hh := YoungDiagram.mem_iff_lt_colLen.mp (deleteCorner_le Λ i hm)
  omega

theorem deleteCorner_injective (Λ : YoungDiagram) : Function.Injective (deleteCorner Λ) := by
  intro i j hij
  have he : ({(i.val.val,Λ.rowLen i.val.val-1)} : Finset (ℕ×ℕ))=
      {(j.val.val,Λ.rowLen j.val.val-1)} := by
    rw [← deleteCorner_sdiff,← deleteCorner_sdiff,hij]
  have hp := Finset.singleton_injective he
  exact Subtype.ext (Fin.ext (Prod.mk.inj hp).1)

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem decrement_corner (P : ℕ→A) (Λ : YoungDiagram) (i : Corner Λ) :
    determinant P (Function.update (fun j : Fin (Λ.colLen 0) => Λ.rowLen j.val)
      i.val (Λ.rowLen i.val.val-1))=diagramExpression P (deleteCorner Λ i) := by
  have he : Function.update (fun j : Fin (Λ.colLen 0) => Λ.rowLen j.val)
      i.val (Λ.rowLen i.val.val-1)=
      fun j : Fin (Λ.colLen 0) => (deleteCorner Λ i).rowLen j.val := by
    funext j
    rw [deleteCorner_rowLen]
    by_cases hj : j=i.val
    · subst j
      simp
    · have hv : j.val≠i.val.val := fun h => hj (Fin.ext h)
      simp [Function.update_of_ne hj,hv]
  rw [he]
  exact determinant_padded_rows P _ _ (deleteCorner_height_le Λ i)

theorem decrement_noncorner (P : ℕ→A) (Λ : YoungDiagram) (i : Fin (Λ.colLen 0))
    (hi : ¬Λ.rowLen (i.val+1)<Λ.rowLen i.val) :
    determinant P (Function.update (fun j : Fin (Λ.colLen 0) => Λ.rowLen j.val)
      i (Λ.rowLen i.val-1))=0 := by
  have hp : 0<Λ.rowLen i.val :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
  have he : Λ.rowLen (i.val+1)=Λ.rowLen i.val :=
    le_antisymm (Λ.rowLen_anti i.val (i.val+1) (by omega)) (Nat.le_of_not_gt hi)
  have hj : i.val+1<Λ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  let j : Fin (Λ.colLen 0) := ⟨i.val+1,hj⟩
  have hne : i≠j := by intro h; have hh := congrArg Fin.val h; dsimp [j] at hh; omega
  unfold determinant
  apply Matrix.det_zero_of_row_eq hne
  funext c
  simp only [matrix,Function.update_self,Function.update_of_ne hne.symm]
  change signedComplete P (((Λ.rowLen i.val-1 : ℕ) : ℤ)-i.val+c.val)=
    signedComplete P ((Λ.rowLen (i.val+1) : ℤ)-(i.val+1)+c.val)
  rw [he]
  congr 1
  omega

theorem diagram_onebox (P : ℕ→A) (Λ : YoungDiagram) :
    (diagramExpression (oneLetter P) Λ).coeff 1=
      ∑ i : Corner Λ, diagramExpression P (deleteCorner Λ i) := by
  change (determinant (oneLetter P) (fun i : Fin (Λ.colLen 0) => Λ.rowLen i.val)).coeff 1=_
  rw [determinant_onebox P _ (fun i =>
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))]
  have he : (∑ i : Fin (Λ.colLen 0),
      determinant P (Function.update (fun j : Fin (Λ.colLen 0) => Λ.rowLen j.val)
        i (Λ.rowLen i.val-1)))=
      ∑ i : Fin (Λ.colLen 0), if Λ.rowLen (i.val+1)<Λ.rowLen i.val then
        determinant P (Function.update (fun j : Fin (Λ.colLen 0) => Λ.rowLen j.val)
          i (Λ.rowLen i.val-1)) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · exact decrement_noncorner P Λ i hi
  rw [he,← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun i : Fin (Λ.colLen 0) => Λ.rowLen (i.val+1)<Λ.rowLen i.val)
    (F := inferInstance) _ (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  exact decrement_corner P Λ i

end Feit.YoungDiagramOneBoxBranchingR6
