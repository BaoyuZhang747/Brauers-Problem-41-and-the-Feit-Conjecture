import Feit.TypeAProjectiveOppositeCycleR8

/-! The opposite forward PGL tuple has literal GL diagonalizations and
contains the SAME original parameter at coordinate zero. The full geometric
centralizer statement uses all projective points. The return fixedness is
an explicit equation for the actual matrix word; identification of this
word with the dual root-datum map remains a separate recognition step. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveCycleParameterR8
open Matrix TypeAProjectiveDiagonalEmbeddingR8 TypeAProjectiveOppositeCycleR8
open ProjectiveDiagonalCentralizerR6
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def matrixPrefix (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L) :
    ℕ→MulAut (GeneralLinearGroup I L)
  | 0 => 1
  | i+1 => (matrixPrefix e b f i).trans
      (WeightCentralizerFrobeniusPowerR6.ambient I L (e i) (b i) (f i))

def scalarPrefix (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L) :
    ℕ→MulAut (I→Lˣ)
  | 0 => 1
  | i+1 => (scalarPrefix e b f i).trans
      (tupleAction I L (e i) (ScalarLabelOptionalFieldR7.unitAction L (b i) (f i)))

theorem prefix_mk (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (i : ℕ) (g : GeneralLinearGroup I L) :
    forwardAction I L (matrixSteps I L e b f) i (ProjGenLinGroup.mk g)=
      ProjGenLinGroup.mk (matrixPrefix I L e b f i g) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ProjectiveMatrixFrobeniusR7.action I L (e i) (b i) (f i)
      (forwardAction I L (matrixSteps I L e b f) i (ProjGenLinGroup.mk g))=_
    rw [ih,ProjectiveMatrixFrobeniusR7.action_mk]
    rfl

theorem matrixPrefix_diagonal (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (i : ℕ) (t : I→Lˣ) :
    matrixPrefix I L e b f i (diagonalUnit L I t)=
      diagonalUnit L I (scalarPrefix I L e b f i t) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change WeightCentralizerFrobeniusPowerR6.ambient I L (e i) (b i) (f i)
      (matrixPrefix I L e b f i (diagonalUnit L I t))=_
    rw [ih,ambient_diagonal]
    rfl

theorem prefix_conjugated_diagonal (e : ℕ→Equiv.Perm I) (b : ℕ→Bool)
    (f : ℕ→L≃+*L) (i : ℕ) (k : GeneralLinearGroup I L) (t : I→Lˣ) :
    forwardAction I L (matrixSteps I L e b f) i
      (ProjGenLinGroup.mk (k*diagonalUnit L I t*k⁻¹))=
      ProjGenLinGroup.mk (matrixPrefix I L e b f i k*
        diagonalUnit L I (scalarPrefix I L e b f i t)*(matrixPrefix I L e b f i k)⁻¹) := by
  rw [prefix_mk]
  simp only [map_mul,map_inv,matrixPrefix_diagonal]

theorem forward_semisimple (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (r : ℕ) (s : ProjGenLinGroup I L)
    (hs : ∃k : GeneralLinearGroup I L,∃t : I→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L I t*k⁻¹)) (i : Fin (r+1)) :
    ∃k : GeneralLinearGroup I L,∃t : I→Lˣ,
      forwardTuple I L (matrixSteps I L e b f) r s i=
        ProjGenLinGroup.mk (k*diagonalUnit L I t*k⁻¹) := by
  obtain ⟨k,t,rfl⟩ := hs
  exact ⟨matrixPrefix I L e b f i.val k,scalarPrefix I L e b f i.val t,
    prefix_conjugated_diagonal I L e b f i.val k t⟩

/-- A genuine fixed product parameter, with coordinate zero unchanged. -/
def parameter (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (v : Equiv.Perm I) (c : Bool) (g : L≃+*L) (r : ℕ) (s : ProjGenLinGroup I L)
    (hs : returnAction I L (matrixSteps I L e b f)
      (ProjectiveMatrixFrobeniusR7.action I L v c g) r s=s) :
    LangFixedTransporterR3.fixedSubgroup (opposite I L (matrixSteps I L e b f)
      (ProjectiveMatrixFrobeniusR7.action I L v c g) r) :=
  ⟨forwardTuple I L (matrixSteps I L e b f) r s,(forward_fixed_iff I L _ _ r s).mpr hs⟩

@[simp] theorem parameter_zero (e : ℕ→Equiv.Perm I) (b : ℕ→Bool) (f : ℕ→L≃+*L)
    (v : Equiv.Perm I) (c : Bool) (g : L≃+*L) (r : ℕ) (s : ProjGenLinGroup I L)
    (hs : returnAction I L (matrixSteps I L e b f)
      (ProjectiveMatrixFrobeniusR7.action I L v c g) r s=s) :
    (parameter I L e b f v c g r s hs).val 0=s := rfl

/-- All hypotheses refer to the original parameter and actual block/matrix
word; no product semisimplicity or product-centralizer premise is supplied. -/
theorem parameter_geometry (w : I→ℤ) (e : ℕ→Equiv.Perm I) (b : ℕ→Bool)
    (f : ℕ→L≃+*L) (v : Equiv.Perm I) (c : Bool) (g : L≃+*L) (r : ℕ)
    (he : ∀j : Fin r,∀a a',w (e j.val a)=w (e j.val a') ↔ w a=w a')
    (s : GeneralLinearGroup I L)
    (hs : returnAction I L (matrixSteps I L e b f)
      (ProjectiveMatrixFrobeniusR7.action I L v c g) r (ProjGenLinGroup.mk s)=ProjGenLinGroup.mk s)
    (hsemi : ∃k : GeneralLinearGroup I L,∃t : I→Lˣ,
      ProjGenLinGroup.mk s=ProjGenLinGroup.mk (k*diagonalUnit L I t*k⁻¹))
    (hcent : FullProjectiveCentralizerR6.fullCentralizer L I s≤
      GeneralLinearWeightCentralizerR6.centralizer I w L) :
    let sR:=parameter I L e b f v c g r (ProjGenLinGroup.mk s) hs
    sR.val 0=ProjGenLinGroup.mk s ∧
      (∀i : Fin (r+1),∃k : GeneralLinearGroup I L,∃t : I→Lˣ,
        sR.val i=ProjGenLinGroup.mk (k*diagonalUnit L I t*k⁻¹)) ∧
      Subgroup.centralizer {sR.val}≤Subgroup.pi Set.univ
        (fun _ : Fin (r+1) => projectiveBlock I L w) := by
  exact ⟨rfl,forward_semisimple I L e b f r (ProjGenLinGroup.mk s) hsemi,
    forward_full_centralizer I L w e b f r he s hcent⟩

end Feit.TypeAProjectiveCycleParameterR8
