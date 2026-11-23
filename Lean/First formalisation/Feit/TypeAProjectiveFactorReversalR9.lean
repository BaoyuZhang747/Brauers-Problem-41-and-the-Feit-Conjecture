import Feit.CycleFactorReversalR9
import Feit.TypeAProjectiveInnerChartsR8
import Feit.TypeAProductTorusR8

/-! Factor reversal on actual lattices, per-factor scalar quotients and
PGL products. The literal target arrows, including every inner correction,
are reversed. The original left wrap is not silently kept at right zero.
No stable-torus normalizer or actual return-map recognition is inferred. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveFactorReversalR9
open Matrix CycleFactorReversalR9 TypeAProjectiveDiagonalEmbeddingR8
open TypeAProjectiveOppositeCycleR8 TypeAProjectiveInnerChartsR8
open TypeADiagonalTorusRepresentationR8 TypeADiagonalLatticesR8

variable (r : ℕ) (I : Type*) [Fintype I] [DecidableEq I]

theorem lattice_pairing (x : Index r→Character I) (y : Index r→Cocharacter I) :
    TypeAProductRootDatumR8.productPairing (Index r) I (reverse r x) (reverse r y)=
      TypeAProductRootDatumR8.productPairing (Index r) I x y := by
  exact Equiv.sum_comp (rho r) (fun j=>pairing I (x j) (y j))

variable (T : Type*) [CommGroup T]

theorem quotient_representative (t : Index r→I→T) :
    reverse r (fun j=>QuotientGroup.mk' (commonScalar I T).range (t j))=
      (fun j=>QuotientGroup.mk' (commonScalar I T).range (reverse r t j)) := rfl

theorem special_evaluation (t : Index r→DiagonalSL I T) (x : Index r→Character I) :
    TypeAProductTorusR8.specialEvaluationEquiv (Index r) I T (reverse r t) (reverse r x)=
      TypeAProductTorusR8.specialEvaluationEquiv (Index r) I T t x := by
  exact Equiv.sum_comp (rho r) (fun j=>evaluate I T (t j) (x j))

theorem projective_evaluation (i₀ : I) (t : Index r→ProjectiveDiagonal I T)
    (y : Index r→Cocharacter I) :
    TypeAProductTorusR8.projectiveEvaluationEquiv (Index r) I T i₀ (reverse r t) (reverse r y)=
      TypeAProductTorusR8.projectiveEvaluationEquiv (Index r) I T i₀ t y := by
  exact Equiv.sum_comp (rho r) (fun j=>(projectiveEvaluation I T (t j)).toAdd (y j))

variable (L : Type*) [Field L]

theorem embedding_square (t : Index r→ProjectiveDiagonal I Lˣ) :
    productEmbedding I L (Index r) (reverse r t)=
      reverse r (productEmbedding I L (Index r) t) := rfl

/-- Every actual inner matrix is relabelled along with its ambient map. -/
theorem matrix_reversal (e : Index r→Equiv.Perm I) (b : Index r→Bool)
    (f : Index r→L≃+*L) (Y : Index r→GeneralLinearGroup I L)
    (x : Index r→ProjGenLinGroup I L) :
    reverse r (leftWord r (fun j=>step I L (e j) (b j) (f j) (Y j)) (reverse r x))=
      rightWord r (fun j=>step I L (reverse r e j) (reverse r b j)
        (reverse r f j) (reverse r Y j)) x :=
  reversal_square r (fun j=>step I L (e j) (b j) (f j) (Y j)) x

theorem chart_square (C : Index r→GeneralLinearGroup I L)
    (t : Index r→ProjectiveDiagonal I Lˣ) :
    reverse r (fun j=>chart I L (C j) (t j))=
      (fun j=>chart I L (reverse r C j) (reverse r t j)) := rfl

/-- The original left wrap, at last, is at target one after reversal.
For length one both are zero; otherwise this is an internal right arrow. -/
theorem reversed_wrap (e : Index r→Equiv.Perm I) (b : Index r→Bool)
    (f : Index r→L≃+*L) (Y : Index r→GeneralLinearGroup I L) :
    step I L (reverse r e 1) (reverse r b 1) (reverse r f 1) (reverse r Y 1)=
      step I L (e (Fin.last r)) (b (Fin.last r)) (f (Fin.last r)) (Y (Fin.last r)) := by
  simp only [reverse,rho_one]

/-- Literal target-coordinate arrows; at zero the arrow is A0. -/
def rightSteps (A : Index r→MulAut (ProjGenLinGroup I L)) :
    ℕ→MulAut (ProjGenLinGroup I L) :=
  fun k=>if h:k<r then A (Fin.succ ⟨k,h⟩) else 1

theorem rightAut_opposite (A : Index r→MulAut (ProjGenLinGroup I L)) :
    rightAut r (ProjGenLinGroup I L) A=
      opposite I L (rightSteps r I L A) (A 0) r := by
  ext x j
  cases j using Fin.cases with
  | zero => change A 0 (x (previous r 0))=A 0 (x (Fin.last r)); rw [previous_zero]
  | succ i =>
    change A i.succ (x (previous r i.succ))=rightSteps r I L A i.val (x i.castSucc)
    simp [previous_succ,rightSteps,i.isLt]

/-- The right target-zero arrow is the original left target-zero arrow.
This equality includes all original wrap and inner data through A. -/
theorem actual_left_fixed (A : Index r→MulAut (ProjGenLinGroup I L))
    (x : Index r→ProjGenLinGroup I L) :
    leftAut r (ProjGenLinGroup I L) A x=x ↔
      opposite I L (rightSteps r I L (reverse r A)) (A 0) r (reverse r x)=reverse r x := by
  have h:=fixed_iff r (fun j=>A j) x
  change leftAut r (ProjGenLinGroup I L) A x=x ↔
    rightAut r (ProjGenLinGroup I L) (reverse r A) (reverse r x)=reverse r x at h
  rw [rightAut_opposite] at h
  simpa only [reverse_zero] using h

end Feit.TypeAProjectiveFactorReversalR9
