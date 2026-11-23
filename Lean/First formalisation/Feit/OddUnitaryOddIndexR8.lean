import Feit.OddUnitaryInverseCycleDiagonalizationR7
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The actual odd-cycle doubling permutation identifies the trace-form
conjugation shift with one inverse-Frobenius rotation. This is finite index
arithmetic, independent of any matrix or toral-duality input. -/

noncomputable section
open scoped Classical
namespace Feit.OddUnitaryOddIndexR8
open OddUnitaryInverseCycleDiagonalizationR7

variable (r : ℕ) (hr : 0 < r) (ho : Odd r)

theorem inverse_double_mod (i : Fin r) :
    (2 * ((doublePermutation r hr ho).symm i).val) % r = i.val := by
  exact congrArg Fin.val ((doublePermutation r hr ho).apply_symm_apply i)

include hr in
theorem rotate_mod (i : Fin r) : (finRotate r i).val = (i.val + 1) % r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  by_cases hi : i = Fin.last r
  · subst i
    simp [finRotate_last]
  · rw [coe_finRotate_of_ne_last hi, Nat.mod_eq_of_lt]
    exact Nat.succ_lt_succ (Fin.val_lt_last hi)

theorem trace_exponents (i : Fin r) :
    Nat.ModEq (2 * r)
      (r + 2 * ((doublePermutation r hr ho).symm (finRotate r i)).val)
      (2 * ((doublePermutation r hr ho).symm i).val + 1) := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul ho.coprime_two_right.symm).mp
  constructor
  · change (_ + _) % 2 = (_ + _) % 2
    have hr2 : r % 2 = 1 := by obtain ⟨k, hk⟩ := ho; omega
    simp [Nat.add_mod, hr2]
  · change (_ + _) % r = (_ + _) % r
    rw [Nat.add_mod, Nat.mod_self, zero_add,
      inverse_double_mod, Nat.add_mod, inverse_double_mod]
    rw [Nat.mod_eq_of_lt (finRotate r i).isLt, rotate_mod r hr]
    simpa only [Nat.mod_eq_of_lt i.isLt] using Nat.add_mod i.val 1 r

end Feit.OddUnitaryOddIndexR8
