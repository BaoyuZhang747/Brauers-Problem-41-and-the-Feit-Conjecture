import Feit.TypeARationalDiagonalR8
import Feit.RationalLatticeSourceInjectivityR9

/-! The actual positive-order numerator relation in the type-A lattice.
Lifting it to coordinates produces exactly ONE common integer constant,
the constant required by the old toral-duality evaluation statement. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALatticeNumeratorRelationR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeADiagonalPeriodR8
variable (I : Type*) [Fintype I] [DecidableEq I] (e : Equiv.Perm I)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (b : Bool)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "d" => q^(orderOf e)-1
local notation "f" => TypeADiagonalPeriodR8.characterEnd I e q
local notation "num" => RationalLatticeDenominatorR8.numerator (Character I) f (orderOf e)

def positiveNumerator (x : Character I) : Character I := (d).sign • num x

theorem difference_positiveNumerator (x : Character I) :
    (f-1 : AddMonoid.End (Character I)) (positiveNumerator I e p k b x)=
      ((d).natAbs:ℤ) • x := by
  change (f-1 : AddMonoid.End (Character I)) ((d).sign • num x)=_
  rw [map_zsmul,RationalLatticeSourceInjectivityR9.difference_numerator
    (Character I) f (orderOf e) (q^(orderOf e)) (character_order_period I e q),
    smul_smul,Int.sign_mul_self]

theorem common_constant (x : Character I) (a beta : I→ℤ)
    (ha : classOf I a=positiveNumerator I e p k b x) (hbeta : classOf I beta=x) :
    ∃c : ℤ,∀i,q*a (e i)-a i=((d).natAbs:ℤ)*beta i+c := by
  have he : classOf I (coordinatePullback I e q a-a)=((d).natAbs:ℤ) • classOf I beta := by
    rw [map_sub]
    change classOf I (fun i=>q*a (e i))-classOf I a=_
    rw [←characterPullback_class]
    change (f-1 : AddMonoid.End (Character I)) (classOf I a)=_
    rw [ha,hbeta]
    exact difference_positiveNumerator I e p k b x
  have hz : classOf I ((coordinatePullback I e q a-a)-((d).natAbs:ℤ) • beta)=0 := by
    rw [map_sub,map_zsmul,he,sub_self]
  obtain ⟨c,hc⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  refine ⟨c,?_⟩
  intro i
  have hi : c=q*a (e i)-a i-((d).natAbs:ℤ)*beta i := by
    simpa [constant,coordinatePullback,zsmul_eq_mul] using congrFun hc i
  omega

end Feit.TypeALatticeNumeratorRelationR9
