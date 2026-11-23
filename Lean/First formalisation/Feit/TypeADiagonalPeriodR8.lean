import Feit.TypeADiagonalFrobeniusR8
import Mathlib.GroupTheory.OrderOfElement

/-! Actual scalar periods of the signed-power permutation on the genuine
diagonal lattices. These periods are derived from the literal finite
coordinate permutation, and can be rationalized for the existing difference
inverse. No inverse to an integral Frobenius arrow is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeADiagonalPeriodR8
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : Equiv.Perm I) (Q : ℤ)

/-- The actual additive maps, retained with their endomorphism carrier. -/
def coordinateEnd : AddMonoid.End (I→ℤ) := coordinatePullback I e Q
def characterEnd : AddMonoid.End (Character I) := characterPullback I e Q
def cocharacterEnd : AddMonoid.End (Cocharacter I) := cocharacterPush I e Q

theorem coordinate_power (m : ℕ) (a : I→ℤ) (i : I) :
    ((coordinateEnd I e Q)^m) a i=Q^m*a ((e^m) i) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change Q*(((coordinateEnd I e Q)^m) a (e i))=_
    rw [ih]
    simp only [pow_succ,Equiv.Perm.mul_apply]
    ring

theorem character_power_class (m : ℕ) (a : I→ℤ) :
    ((characterEnd I e Q)^m) (classOf I a)=
      classOf I (fun i=>Q^m*a ((e^m) i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change characterPullback I e Q (((characterEnd I e Q)^m) (classOf I a))=_
    rw [ih,characterPullback_class]
    apply congrArg (classOf I)
    funext i
    simp only [pow_succ,Equiv.Perm.mul_apply]
    ring

theorem cocharacter_power (m : ℕ) (y : Cocharacter I) (i : I) :
    (((cocharacterEnd I e Q)^m) y).val i=Q^m*y.val ((e.symm^m) i) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change Q*((((cocharacterEnd I e Q)^m) y).val (e.symm i))=_
    rw [ih]
    simp only [pow_succ,Equiv.Perm.mul_apply]
    ring

theorem character_scalar_period (m : ℕ) (hm : e^m=1) :
    (characterEnd I e Q)^m=(Q^m) • (1 : AddMonoid.End (Character I)) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  change ((characterEnd I e Q)^m) (classOf I a)=(Q^m) • classOf I a
  rw [character_power_class,hm]
  change classOf I (fun i=>Q^m*a i)=(Q^m) • classOf I a
  have ha : (Q^m) • a=(fun i=>Q^m*a i) := by
    funext i
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
  rw [←ha]
  exact map_zsmul (classOf I) (Q^m) a

theorem cocharacter_scalar_period (m : ℕ) (hm : e^m=1) :
    (cocharacterEnd I e Q)^m=(Q^m) • (1 : AddMonoid.End (Cocharacter I)) := by
  have hi : e.symm^m=1 := by
    change (e⁻¹)^m=1
    rw [inv_pow,hm,inv_one]
  apply AddMonoidHom.ext
  intro y
  apply Subtype.ext
  funext i
  change (((cocharacterEnd I e Q)^m) y).val i=Q^m*y.val i
  rw [cocharacter_power,hi]
  rfl

theorem character_order_period :
    (characterEnd I e Q)^(orderOf e)=
      (Q^(orderOf e)) • (1 : AddMonoid.End (Character I)) :=
  character_scalar_period I e Q (orderOf e) (pow_orderOf_eq_one e)

theorem cocharacter_order_period :
    (cocharacterEnd I e Q)^(orderOf e)=
      (Q^(orderOf e)) • (1 : AddMonoid.End (Cocharacter I)) :=
  cocharacter_scalar_period I e Q (orderOf e) (pow_orderOf_eq_one e)

end Feit.TypeADiagonalPeriodR8
