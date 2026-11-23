import Feit.WeightFiberCycleR6
import Feit.WeightCentralizerBlockActionR6
import Feit.SkewCyclicProductLangR6

/-! Literal cycle coordinates for the original equality-weight centralizer.
Powers e^i identify every fibre with the base fibre. Interior transitions
are coefficient/optional graph maps; the wrap contains the genuine return
permutation e^r on the base fibre. Only the action formulas are consumed
from SkewCyclicProductLangR6, not its Lang-surjectivity implication. -/

noncomputable section
open scoped Classical
namespace Feit.WeightFiberCycleActionR6
open Matrix WeightedZeroGradeBlocksR3 GeneralLinearWeightCentralizerR6
open GeneralLinearWeightBlocksR6 WeightFiberPermutationR6 WeightFiberCycleR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerSemilinearR6
open MatrixGraphFrobeniusR3

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (L : Type*) [Field L] (e : Equiv.Perm I)
  (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)

def powerBlockEquiv (a : Weight w) (i : ℕ) :
    GeneralLinearGroup (Fiber w a) L ≃*
      GeneralLinearGroup (Fiber w (((weightPermutation I w e he)^i) a)) L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L (powerFiberEquiv I w e he a i)).toMulEquiv

def coordinates (a : Weight w) (r : ℕ) :
    centralizer I w L →* (Fin r → GeneralLinearGroup (Fiber w a) L) where
  toFun g i := (powerBlockEquiv I w L e he a i.val).symm
    (centralizerEquiv I w L g (((weightPermutation I w e he)^i.val) a))
  map_one' := by funext i; simp only [map_one, Pi.one_apply]
  map_mul' g h := by funext i; simp only [map_mul, Pi.mul_apply]

theorem coordinates_entry (a : Weight w) (r : ℕ) (g : centralizer I w L)
    (i : Fin r) (x y : Fiber w a) :
    (coordinates I w L e he a r g i).val x y=
      g.val.val ((e^i.val) x.val) ((e^i.val) y.val) := rfl

theorem coordinates_inverse_entry (a : Weight w) (r : ℕ) (g : centralizer I w L)
    (i : Fin r) (x y : Fiber w a) :
    (coordinates I w L e he a r g i).inv x y=
      g.val.inv ((e^i.val) x.val) ((e^i.val) y.val) := rfl

def localAction (a : Weight w) (graph : Bool) (f : L ≃+* L) :
    MulAut (GeneralLinearGroup (Fiber w a) L) :=
  optionalGraph (Fiber w a) L graph * coefficients f

def returnAction (a : Weight w) (r : ℕ)
    (hclose : ((weightPermutation I w e he)^r) a=a) :
    MulAut (GeneralLinearGroup (Fiber w a) L) :=
  reindex (Fiber w a) L (returnPermutation I w e he a r hclose)

theorem returnAction_entry (a : Weight w) (r : ℕ)
    (hclose : ((weightPermutation I w e he)^r) a=a)
    (g : GeneralLinearGroup (Fiber w a) L) (x y : Fiber w a) :
    (returnAction I w L e he a r hclose g).val x y=
      g.val ((returnPermutation I w e he a r hclose).symm x)
        ((returnPermutation I w e he a r hclose).symm y) := rfl

private theorem predecessor_power (r : ℕ) (x : I) :
    e.symm ((e^(r+1)) x)=(e^r) x := by
  rw [pow_succ']
  exact e.symm_apply_apply ((e^r) x)

private theorem return_predecessor (r : ℕ) (x : I) :
    (e^r) ((e^(r+1)).symm x)=e.symm x := by
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change (e * e^r) ((e^(r+1)).symm x)=x
  rw [← pow_succ']
  exact (e^(r+1)).apply_symm_apply x

theorem coordinates_action_succ (a : Weight w) (r : ℕ)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) (i : Fin r) :
    coordinates I w L e he a (r+1) (action I L w e he graph f g) i.succ=
      localAction I w L a graph f (coordinates I w L e he a (r+1) g i.castSucc) := by
  apply Units.ext
  ext x y
  cases graph
  · change f (g.val.val (e.symm ((e^(i.val+1)) x.val))
        (e.symm ((e^(i.val+1)) y.val)))=
      f (g.val.val ((e^i.val) x.val) ((e^i.val) y.val))
    rw [predecessor_power, predecessor_power]
  · change f (g.val.inv (e.symm ((e^(i.val+1)) y.val))
        (e.symm ((e^(i.val+1)) x.val)))=
      f (g.val.inv ((e^i.val) y.val) ((e^i.val) x.val))
    rw [predecessor_power, predecessor_power]

theorem coordinates_action_zero (a : Weight w) (r : ℕ)
    (hclose : ((weightPermutation I w e he)^(r+1)) a=a)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    coordinates I w L e he a (r+1) (action I L w e he graph f g) 0=
      returnAction I w L e he a (r+1) hclose
        (localAction I w L a graph f (coordinates I w L e he a (r+1) g (Fin.last r))) := by
  apply Units.ext
  ext x y
  cases graph
  · change f (g.val.val (e.symm x.val) (e.symm y.val))=
      f (g.val.val ((e^r) ((e^(r+1)).symm x.val))
        ((e^r) ((e^(r+1)).symm y.val)))
    rw [return_predecessor, return_predecessor]
  · change f (g.val.inv (e.symm y.val) (e.symm x.val))=
      f (g.val.inv ((e^r) ((e^(r+1)).symm y.val))
        ((e^r) ((e^(r+1)).symm x.val)))
    rw [return_predecessor, return_predecessor]

theorem coordinates_action (a : Weight w) (r : ℕ)
    (hclose : ((weightPermutation I w e he)^(r+1)) a=a)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    coordinates I w L e he a (r+1) (action I L w e he graph f g)=
      SkewCyclicProductLangR6.successorAction (localAction I w L a graph f)
        (returnAction I w L e he a (r+1) hclose) r
        (coordinates I w L e he a (r+1) g) := by
  funext i
  cases i using Fin.cases with
  | zero => exact coordinates_action_zero I w L e he a r hclose graph f g
  | succ i => exact coordinates_action_succ I w L e he a r graph f g i

theorem actual_cycle_closed (a : Weight w) :
    ((weightPermutation I w e he)^(cycleLength I w e he a-1+1)) a=a := by
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (cycleLength_pos I w e he a))]
  exact cycle_closed I w e he a

theorem actual_coordinates_action (a : Weight w)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    coordinates I w L e he a (cycleLength I w e he a-1+1)
      (action I L w e he graph f g)=
      SkewCyclicProductLangR6.successorAction (localAction I w L a graph f)
        (returnAction I w L e he a (cycleLength I w e he a-1+1)
          (actual_cycle_closed I w e he a)) (cycleLength I w e he a-1)
        (coordinates I w L e he a (cycleLength I w e he a-1+1) g) :=
  coordinates_action I w L e he a _ (actual_cycle_closed I w e he a) graph f g

end Feit.WeightFiberCycleActionR6
