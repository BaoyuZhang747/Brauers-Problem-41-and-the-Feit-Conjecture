import Feit.WeightFiberPermutationR6
import Feit.GeneralLinearWeightBlocksR6
import Feit.WeightCentralizerFrobeniusPowerR6

/-! Explicit block coordinates for the actual permutation/graph/coefficient
action on the equality-weight centralizer. The existing block equivalence
is reused unchanged. All component comparisons and the original matrix
inclusion square are proved from literal entries. No Lang premise occurs. -/

noncomputable section
open scoped Classical
namespace Feit.WeightCentralizerBlockActionR6
open Matrix WeightedZeroGradeBlocksR3 GeneralLinearWeightCentralizerR6
open GeneralLinearWeightBlocksR6 WeightFiberPermutationR6
open WeightCentralizerFrobeniusPowerR6 MatrixGraphFrobeniusR3

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (L : Type*) [Field L]

def blockReindex (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b) :
    GeneralLinearGroup (Fiber w a) L ≃* GeneralLinearGroup (Fiber w b) L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L (fiberEquiv I w e he a b hab)).toMulEquiv

def blockStep (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b)
    (graph : Bool) (f : L ≃+* L) :
    GeneralLinearGroup (Fiber w a) L ≃* GeneralLinearGroup (Fiber w b) L :=
  ((optionalGraph (Fiber w a) L graph) * coefficients f).trans
    (blockReindex I w L e he a b hab)

theorem blockStep_false_entry (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b)
    (f : L ≃+* L) (g : GeneralLinearGroup (Fiber w a) L) (i j : Fiber w b) :
    (blockStep I w L e he a b hab false f g).val i j=
      f (g.val ((fiberEquiv I w e he a b hab).symm i)
        ((fiberEquiv I w e he a b hab).symm j)) := rfl

theorem blockStep_true_entry (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (a b : Weight w) (hab : weightPermutation I w e he a=b)
    (f : L ≃+* L) (g : GeneralLinearGroup (Fiber w a) L) (i j : Fiber w b) :
    (blockStep I w L e he a b hab true f g).val i j=
      f (g.inv ((fiberEquiv I w e he a b hab).symm j)
        ((fiberEquiv I w e he a b hab).symm i)) := rfl

theorem centralizerEquiv_action_at (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L)
    (a b : Weight w) (hab : weightPermutation I w e he a=b) :
    centralizerEquiv I w L (action I L w e he graph f g) b=
      blockStep I w L e he a b hab graph f (centralizerEquiv I w L g a) := by
  apply Units.ext
  ext i j
  cases graph <;> rfl

/-- The actual centralizer action in the existing literal product coordinates. -/
def productAction (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) : MulAut (Factors I w L) :=
  (centralizerEquiv I w L).symm.trans
    ((action I L w e he graph f).trans (centralizerEquiv I w L))

theorem transport_action (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    centralizerEquiv I w L (action I L w e he graph f g)=
      productAction I w L e he graph f (centralizerEquiv I w L g) := by
  change _=centralizerEquiv I w L
    (action I L w e he graph f ((centralizerEquiv I w L).symm (centralizerEquiv I w L g)))
  rw [MulEquiv.symm_apply_apply]

theorem productAction_at (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (B : Factors I w L)
    (a b : Weight w) (hab : weightPermutation I w e he a=b) :
    productAction I w L e he graph f B b=
      blockStep I w L e he a b hab graph f (B a) := by
  change centralizerEquiv I w L
    (action I L w e he graph f ((centralizerEquiv I w L).symm B)) b=_
  rw [centralizerEquiv_action_at I w L e he graph f _ a b hab,
    MulEquiv.apply_symm_apply]

theorem productAction_previous (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (B : Factors I w L) (b : Weight w) :
    productAction I w L e he graph f B b=
      blockStep I w L e he ((weightPermutation I w e he).symm b) b
        ((weightPermutation I w e he).apply_symm_apply b) graph f
        (B ((weightPermutation I w e he).symm b)) :=
  productAction_at I w L e he graph f B _ b _

theorem inclusion_square (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (B : Factors I w L) :
    assembleUnit I w L (productAction I w L e he graph f B)=
      ambient I L e graph f (assembleUnit I w L B) := by
  exact congrArg (fun g : centralizer I w L => g.val)
    ((centralizerEquiv I w L).symm_apply_apply
      (action I L w e he graph f ((centralizerEquiv I w L).symm B)))

theorem inclusion_false_entry (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (f : L ≃+* L) (B : Factors I w L) (i j : I) :
    (assembleUnit I w L (productAction I w L e he false f B)).val i j=
      f ((assembleUnit I w L B).val (e.symm i) (e.symm j)) := by
  rw [inclusion_square]
  rfl

theorem inclusion_true_entry (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (f : L ≃+* L) (B : Factors I w L) (i j : I) :
    (assembleUnit I w L (productAction I w L e he true f B)).val i j=
      f ((assembleUnit I w L B).inv (e.symm j) (e.symm i)) := by
  rw [inclusion_square]
  rfl

end Feit.WeightCentralizerBlockActionR6
