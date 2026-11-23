import Feit.TypeAProductCyclicLatticeR9

/-! The literal cyclic return is a signed-power pullback by its composed
coordinate permutation. Its scalar period and prime-to-characteristic
denominator are derived, retaining the actual order of all arrows. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductReturnPeriodR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeADiagonalPeriodR8
open TypeAProductCyclicLatticeR9 CyclicLatticeCokernelR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : ℕ→Equiv.Perm I) (Q : ℤ)

def prefixPermutation : ℕ→Equiv.Perm I
  | 0 => 1
  | n+1 => e n*prefixPermutation n

theorem prefix_class (n : ℕ) (a : I→ℤ) :
    pullPrefix (Character I) (arrows I e Q) n (classOf I a)=
      classOf I (fun i=>Q^n*a (prefixPermutation I e n i)) := by
  induction n generalizing a with
  | zero => simp [prefixPermutation]
  | succ n ih =>
    rw [prefix_succ]
    change pullPrefix (Character I) (arrows I e Q) n
      (characterPullback I (e n) Q (classOf I a))=_
    rw [characterPullback_class,ih]
    apply congrArg (classOf I)
    funext i
    simp only [prefixPermutation,Equiv.Perm.mul_apply,pow_succ]
    ring

theorem returnEnd_eq_characterEnd (r : ℕ) :
    returnEnd I e Q r=characterEnd I (prefixPermutation I e (r+1)) (Q^(r+1)) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  change pullPrefix (Character I) (arrows I e Q) (r+1) (classOf I a)=
    characterPullback I (prefixPermutation I e (r+1)) (Q^(r+1)) (classOf I a)
  rw [prefix_class,characterPullback_class]

theorem return_scalar_period (r : ℕ) :
    (returnEnd I e Q r)^(orderOf (prefixPermutation I e (r+1)))=
      (Q^((r+1)*orderOf (prefixPermutation I e (r+1)))) •
        (1 : AddMonoid.End (Character I)) := by
  rw [returnEnd_eq_characterEnd,character_order_period,←pow_mul]

variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b

include hk in
theorem return_scalar_ne_one (r : ℕ) :
    ((q^((r+1)*orderOf (prefixPermutation I e (r+1))) : ℤ) : ℚ)≠1 := by
  rw [Int.cast_pow]
  exact SignedPrimeTorusDenominatorR8.rational_power_ne_one p k
    ((r+1)*orderOf (prefixPermutation I e (r+1))) hk
    (Nat.mul_pos (Nat.succ_pos r) (orderOf_pos _)) b

include hk in
theorem return_denominator_coprime (r : ℕ) :
    (q^((r+1)*orderOf (prefixPermutation I e (r+1)))-1).natAbs.Coprime p :=
  SignedPrimeTorusDenominatorR8.denominator_coprime p k
    ((r+1)*orderOf (prefixPermutation I e (r+1))) hk
    (Nat.mul_pos (Nat.succ_pos r) (orderOf_pos _)) b

end Feit.TypeAProductReturnPeriodR9
