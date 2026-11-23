import Feit.FullProjectiveCentralizerTransportR6
import Feit.BlockReversalProjectiveTransportR7
import Feit.ProjectiveMatrixFrobeniusR7
import Feit.WeightBlockReversalR7

/-! Literal reindexing of the original diagonal parameter and its FULL
projective centralizer. This preserves actual scalar matrices, block entries,
and arbitrary coefficient maps; no rational or DL premise is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceParameterReindexR7
open Matrix GeneralLinearWeightCentralizerR6 FullProjectiveCentralizerR6
open ProjectiveDiagonalCentralizerR6
variable (I J L : Type*) [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Field L] (a : I ≃ J)

def matrixEquiv : GeneralLinearGroup I L ≃* GeneralLinearGroup J L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L a).toMulEquiv

theorem scalar (z : Lˣ) : matrixEquiv I J L a (GeneralLinearGroup.scalar I z)=
    GeneralLinearGroup.scalar J z := by
  apply Units.ext
  ext i j
  change (if a.symm i=a.symm j then (z:L) else 0)=(if i=j then (z:L) else 0)
  simp only [a.symm.injective.eq_iff]

theorem diagonal (u : I → Lˣ) : matrixEquiv I J L a (diagonalUnit L I u)=
    diagonalUnit L J (u ∘ a.symm) := by
  apply Units.ext
  ext i j
  change (if a.symm i=a.symm j then (u (a.symm i):L) else 0)=
    (if i=j then (u (a.symm i):L) else 0)
  simp only [a.symm.injective.eq_iff]

theorem block_iff (w : I → ℤ) (g : GeneralLinearGroup I L) :
    matrixEquiv I J L a g∈centralizer J (w ∘ a.symm) L ↔g∈centralizer I w L := by
  rw [mem_centralizer,mem_centralizer]
  constructor
  · intro h i j hij
    have he := h (a i) (a j)
      (by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hij)
    change g.val (a.symm (a i)) (a.symm (a j))=0 at he
    simpa only [Equiv.symm_apply_apply] using he
  · intro h i j hij
    exact h (a.symm i) (a.symm j) hij

theorem full_iff (s g : GeneralLinearGroup I L) :
    matrixEquiv I J L a g∈fullCentralizer L J (matrixEquiv I J L a s) ↔
      g∈fullCentralizer L I s :=
  FullProjectiveCentralizerTransportR6.equiv_mem (matrixEquiv I J L a)
    (MulEquiv.refl Lˣ) (scalar I J L a) s g

theorem projective_full_contained (w : I → ℤ) (s : GeneralLinearGroup I L)
    (hs : fullCentralizer L I s≤centralizer I w L)
    (x : ProjGenLinGroup J L)
    (hx : Commute x (ProjGenLinGroup.mk (matrixEquiv I J L a s))) :
    x∈(centralizer J (w ∘ a.symm) L).map ProjGenLinGroup.mk := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  let k := (matrixEquiv I J L a).symm g
  have hg : g∈fullCentralizer L J (matrixEquiv I J L a s) := by
    change ProjGenLinGroup.mk g∈Subgroup.centralizer {ProjGenLinGroup.mk (matrixEquiv I J L a s)}
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact hx.eq
  have hk : k∈fullCentralizer L I s := by
    apply (full_iff I J L a s k).mp
    simpa only [k,MulEquiv.apply_symm_apply] using hg
  refine ⟨g,?_,rfl⟩
  simpa only [k,MulEquiv.apply_symm_apply,SetLike.mem_coe] using
    (block_iff I J L a w k).mpr (hs hk)

theorem naturality (A : Type*) [CommRing A] (f : L →+* A)
    (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.map f (matrixEquiv I J L a g)=
      Units.mapEquiv (Matrix.reindexRingEquiv A a).toMulEquiv (GeneralLinearGroup.map f g) := by
  apply Units.ext
  rfl

end Feit.SourceParameterReindexR7
