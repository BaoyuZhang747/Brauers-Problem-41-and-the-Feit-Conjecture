import Feit.WeightFiberPermutationR6
import Feit.PermutationSquareCycleGeometryR6
import Mathlib.GroupTheory.OrderOfElement

/-! Actual powers of an index permutation trivialize the weight fibres along
each of its weight cycles. The return map is the restriction of e^r to the
base fibre and is not assumed to be the identity. Minimal-period coordinates
enumerate exactly the original cycle, with its actual positive length. -/

noncomputable section
namespace Feit.WeightFiberCycleR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)
open WeightFiberPermutationR6

variable (I : Type*) (w : I → ℤ) (e : Equiv.Perm I)
  (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
include he

theorem power_preserves (m : ℕ) (i j : I) :
    w ((e^m) i)=w ((e^m) j) ↔ w i=w j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    exact (he ((e^m) i) ((e^m) j)).trans ih

theorem power_weight_value (a : Weight w) (i : Fiber w a) (m : ℕ) :
    (((weightPermutation I w e he)^m) a).val=w ((e^m) i.val) := by
  induction m with
  | zero => exact i.property.symm
  | succ m ih =>
    rw [pow_succ', pow_succ']
    exact weightPermutation_value I w e he _ ⟨(e^m) i.val, ih.symm⟩

theorem power_weight (a : Weight w) (m : ℕ) :
    weightPermutation I w (e^m) (power_preserves I w e he m) a=
      ((weightPermutation I w e he)^m) a := by
  apply Subtype.ext
  let i : Fiber w a := ⟨Classical.choose a.property, Classical.choose_spec a.property⟩
  exact (weightPermutation_value I w (e^m) (power_preserves I w e he m) a i).trans
    (power_weight_value I w e he a i m).symm

def powerFiberEquiv (a : Weight w) (m : ℕ) :
    Fiber w a ≃ Fiber w (((weightPermutation I w e he)^m) a) :=
  fiberEquiv I w (e^m) (power_preserves I w e he m) a _ (power_weight I w e he a m)

theorem powerFiberEquiv_value (a : Weight w) (m : ℕ) (i : Fiber w a) :
    (powerFiberEquiv I w e he a m i).val=(e^m) i.val := rfl

theorem powerFiberEquiv_symm_value (a : Weight w) (m : ℕ)
    (i : Fiber w (((weightPermutation I w e he)^m) a)) :
    ((powerFiberEquiv I w e he a m).symm i).val=(e^m).symm i.val := rfl

def stepFiberEquiv (a : Weight w) (m : ℕ) :
    Fiber w (((weightPermutation I w e he)^m) a) ≃
      Fiber w (((weightPermutation I w e he)^(m+1)) a) :=
  fiberEquiv I w e he _ _ (by rw [pow_succ']; rfl)

theorem powerFiberEquiv_succ (a : Weight w) (m : ℕ) :
    (powerFiberEquiv I w e he a m).trans (stepFiberEquiv I w e he a m)=
      powerFiberEquiv I w e he a (m+1) := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change e ((e^m) i.val)=(e^(m+1)) i.val
  rw [pow_succ']
  rfl

def returnPermutation (a : Weight w) (r : ℕ)
    (hclose : ((weightPermutation I w e he)^r) a=a) : Equiv.Perm (Fiber w a) :=
  fiberEquiv I w (e^r) (power_preserves I w e he r) a a
    ((power_weight I w e he a r).trans hclose)

theorem returnPermutation_value (a : Weight w) (r : ℕ)
    (hclose : ((weightPermutation I w e he)^r) a=a) (i : Fiber w a) :
    (returnPermutation I w e he a r hclose i).val=(e^r) i.val := rfl

theorem returnPermutation_symm_value (a : Weight w) (r : ℕ)
    (hclose : ((weightPermutation I w e he)^r) a=a) (i : Fiber w a) :
    ((returnPermutation I w e he a r hclose).symm i).val=(e^r).symm i.val := rfl

def cycleLength (a : Weight w) : ℕ :=
  Function.minimalPeriod (weightPermutation I w e he) a

theorem cycle_closed (a : Weight w) :
    ((weightPermutation I w e he)^(cycleLength I w e he a)) a=a :=
  Function.iterate_minimalPeriod

theorem cycleLength_pos [Fintype I] (a : Weight w) :
    0<cycleLength I w e he a := by
  have hp : Function.IsPeriodicPt (weightPermutation I w e he)
      (orderOf (weightPermutation I w e he)) a := by
    change ((weightPermutation I w e he)^orderOf (weightPermutation I w e he)) a=a
    rw [pow_orderOf_eq_one]
    rfl
  exact hp.minimalPeriod_pos (orderOf_pos _)

def cyclePoint (a : Weight w) (i : Fin (cycleLength I w e he a)) :
    {b : Weight w // (weightPermutation I w e he).SameCycle a b} :=
  ⟨((weightPermutation I w e he)^i.val) a, ⟨(i.val : ℤ), by rw [zpow_natCast]⟩⟩

theorem cyclePoint_injective (a : Weight w) :
    Function.Injective (cyclePoint I w e he a) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Subtype.val hij
  exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hv

def cycleEquiv [Fintype I] (a : Weight w) :
    Fin (cycleLength I w e he a) ≃
      {b : Weight w // (weightPermutation I w e he).SameCycle a b} := by
  classical
  apply Equiv.ofBijective (cyclePoint I w e he a)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨cyclePoint_injective I w e he a, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact (PermutationSquareCycleGeometryR6.cycle_card (weightPermutation I w e he) a).symm

theorem cycleEquiv_value [Fintype I] (a : Weight w)
    (i : Fin (cycleLength I w e he a)) :
    (cycleEquiv I w e he a i).val=((weightPermutation I w e he)^i.val) a := rfl

def cycleReturn (a : Weight w) : Equiv.Perm (Fiber w a) :=
  returnPermutation I w e he a (cycleLength I w e he a) (cycle_closed I w e he a)

theorem cycleReturn_value (a : Weight w) (i : Fiber w a) :
    (cycleReturn I w e he a i).val=(e^(cycleLength I w e he a)) i.val := rfl

end Feit.WeightFiberCycleR6
