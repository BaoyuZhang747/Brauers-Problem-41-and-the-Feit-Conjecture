import Feit.TypeAProductTorusR8
import Feit.TypeADiagonalPeriodR8

/-! A scalar period of the actual product-lattice word with uniform signed
scalar. The period is derived from its finite permutation of pairs (j,i),
while each factor retains its own common-constant quotient. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductPeriodR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeAProductTorusR8
variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable (p : Equiv.Perm J) (e : J→Equiv.Perm I)

def coordinatePermutation : Equiv.Perm (J×I) where
  toFun x := (p x.1,e x.1 x.2)
  invFun y := (p.symm y.1,(e (p.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

def classes : (J×I→ℤ)→+(J→Character I) where
  toFun a j := classOf I (fun i=>a (j,i))
  map_zero' := by ext j; exact map_zero (classOf I)
  map_add' a b := by ext j; exact map_add (classOf I) (fun i=>a (j,i)) (fun i=>b (j,i))

theorem classes_surjective : Function.Surjective (classes J I) := by
  intro x
  choose a ha using fun j=>QuotientAddGroup.mk'_surjective (constant I).range (x j)
  exact ⟨fun z=>a z.1 z.2,funext ha⟩

variable (Q : ℤ)

def primalEnd : AddMonoid.End (J→Character I) := primalPullback J I p e (fun _=>Q)

theorem primal_classes (a : J×I→ℤ) :
    primalEnd J I p e Q (classes J I a)=
      classes J I (fun z=>Q*a (coordinatePermutation J I p e z)) := by
  funext j
  exact characterPullback_class I (e j) Q (fun i=>a (p j,i))

theorem primal_power_classes (m : ℕ) (a : J×I→ℤ) :
    ((primalEnd J I p e Q)^m) (classes J I a)=
      classes J I (fun z=>Q^m*a (((coordinatePermutation J I p e)^m) z)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change primalEnd J I p e Q (((primalEnd J I p e Q)^m) (classes J I a))=_
    rw [ih,primal_classes]
    apply congrArg (classes J I)
    funext z
    simp only [pow_succ,Equiv.Perm.mul_apply]
    ring

theorem primal_scalar_period (m : ℕ) (hm : (coordinatePermutation J I p e)^m=1) :
    (primalEnd J I p e Q)^m=Q^m • (1 : AddMonoid.End (J→Character I)) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := classes_surjective J I x
  change ((primalEnd J I p e Q)^m) (classes J I a)=Q^m • classes J I a
  rw [primal_power_classes,hm]
  change classes J I (fun z=>Q^m*a z)=Q^m • classes J I a
  have ha : Q^m • a=(fun z=>Q^m*a z) := by
    funext z
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
  rw [←ha]
  exact map_zsmul (classes J I) (Q^m) a

theorem primal_order_period :
    (primalEnd J I p e Q)^(orderOf (coordinatePermutation J I p e))=
      Q^(orderOf (coordinatePermutation J I p e)) • (1 : AddMonoid.End (J→Character I)) :=
  primal_scalar_period J I p e Q _ (pow_orderOf_eq_one _)

end Feit.TypeAProductPeriodR9
