import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-! The literal J5 in the original E8 matrix table. Only its determinant,
orders in characteristics two and five, and scalar-power separation are
proved. The original pinned SL5 embedding is a separate source input. -/
noncomputable section
namespace Feit.E8JordanFiveR37
open Matrix
open scoped MatrixGroups
set_option Elab.async false

variable {k : Type*} [Field k]

-- The installed Matrix.CharP source has no object in this cache. Its
-- diagonal-cast proof is restricted here to the exact Fin 5 matrix type.
local instance matrixCharP (p : ℕ) [CharP k p] :
    CharP (Matrix (Fin 5) (Fin 5) k) p where
  cast_eq_zero_iff n := by
    simp_rw [← diagonal_natCast, ← diagonal_zero, diagonal_eq_diagonal_iff,
      CharP.cast_eq_zero_iff k p n, forall_const]

def shift : Matrix (Fin 5) (Fin 5) k :=
  !![0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1;
     0, 0, 0, 0, 0]

def jordan : Matrix (Fin 5) (Fin 5) k :=
  !![1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 1, 1;
     0, 0, 0, 0, 1]

theorem jordan_eq_one_add : (jordan : Matrix (Fin 5) (Fin 5) k) = 1 + shift := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jordan, shift, Matrix.add_apply]

theorem shift_square : (shift : Matrix (Fin 5) (Fin 5) k) ^ 2 =
    !![0, 0, 1, 0, 0;
       0, 0, 0, 1, 0;
       0, 0, 0, 0, 1;
       0, 0, 0, 0, 0;
       0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shift, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

theorem shift_fourth : (shift : Matrix (Fin 5) (Fin 5) k) ^ 4 =
    !![0, 0, 0, 0, 1;
       0, 0, 0, 0, 0;
       0, 0, 0, 0, 0;
       0, 0, 0, 0, 0;
       0, 0, 0, 0, 0] := by
  change (shift : Matrix (Fin 5) (Fin 5) k) ^ (2 + 2) = _
  rw [pow_add, shift_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

theorem shift_fifth : (shift : Matrix (Fin 5) (Fin 5) k) ^ 5 = 0 := by
  change (shift : Matrix (Fin 5) (Fin 5) k) ^ (4 + 1) = 0
  rw [pow_add, pow_one, shift_fourth]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shift, Matrix.mul_apply, Fin.sum_univ_succ]

theorem jordan_det : (jordan : Matrix (Fin 5) (Fin 5) k).det = 1 := by
  have ht : (jordan : Matrix (Fin 5) (Fin 5) k).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [jordan] at *
  rw [Matrix.det_of_isUpperTriangular ht]
  norm_num [jordan, Fin.prod_univ_succ]

def element : SL(5, k) := ⟨jordan, jordan_det⟩

theorem jordan_power_last (n : ℕ) :
    ((jordan : Matrix (Fin 5) (Fin 5) k) ^ n) 4 4 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      simpa [jordan, Fin.sum_univ_succ] using ih

/-- Every scalar power of the SAME literal J5 is the identity. -/
theorem scalar_power_eq_one (n : ℕ) (c : k)
    (h : ((element ^ n : SL(5, k)) : Matrix (Fin 5) (Fin 5) k) = c • 1) :
    (element : SL(5, k)) ^ n = 1 := by
  have he := congrArg (fun M : Matrix (Fin 5) (Fin 5) k => M 4 4) h
  change ((jordan : Matrix (Fin 5) (Fin 5) k) ^ n) 4 4 = c * 1 at he
  rw [jordan_power_last, mul_one] at he
  apply Subtype.ext
  change ((element ^ n : SL(5, k)) : Matrix (Fin 5) (Fin 5) k) = (1 : Matrix (Fin 5) (Fin 5) k)
  simpa only [← he, one_smul] using h

theorem jordan_four_char_two [CharP k 2] :
    (jordan : Matrix (Fin 5) (Fin 5) k) ^ 4 = 1 + shift ^ 4 := by
  rw [jordan_eq_one_add]
  simpa only [show (2 : ℕ) ^ 2 = 4 from by decide, one_pow] using
    (add_pow_char_pow_of_commute (R := Matrix (Fin 5) (Fin 5) k) 2 2
      (Commute.one_left shift))

theorem element_eight [CharP k 2] : (element : SL(5, k)) ^ 8 = 1 := by
  apply Subtype.ext
  change (jordan : Matrix (Fin 5) (Fin 5) k) ^ 8 = 1
  rw [jordan_eq_one_add]
  have hz : (shift : Matrix (Fin 5) (Fin 5) k) ^ 8 = 0 := by
    rw [show 8 = 5 + 3 from rfl, pow_add, shift_fifth, zero_mul]
  simpa only [show (2 : ℕ) ^ 3 = 8 from by decide, one_pow, hz, add_zero] using
    (add_pow_char_pow_of_commute (R := Matrix (Fin 5) (Fin 5) k) 2 3
      (Commute.one_left shift))

/-- The displayed J5 has order eight in characteristic two. -/
theorem element_order_eight [CharP k 2] : orderOf (element : SL(5, k)) = 8 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · intro h
    have he := congrArg (fun g : SL(5, k) => g 0 4) h
    change ((jordan : Matrix (Fin 5) (Fin 5) k) ^ 4) 0 4 = 0 at he
    rw [jordan_four_char_two, shift_fourth] at he
    have bad : (1 : k) = 0 := by simpa using he
    exact one_ne_zero bad
  · exact element_eight

theorem element_five [CharP k 5] : (element : SL(5, k)) ^ 5 = 1 := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply Subtype.ext
  change (jordan : Matrix (Fin 5) (Fin 5) k) ^ 5 = 1
  rw [jordan_eq_one_add]
  simpa only [one_pow, shift_fifth, add_zero] using
    (add_pow_char_of_commute (R := Matrix (Fin 5) (Fin 5) k) 5
      (Commute.one_left shift))

/-- The displayed J5 has order five in characteristic five. -/
theorem element_order_five [CharP k 5] : orderOf (element : SL(5, k)) = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply orderOf_eq_prime element_five
  intro h
  have he := congrArg (fun g : SL(5, k) => g 0 1) h
  change (1 : k) = 0 at he
  exact one_ne_zero he

end Feit.E8JordanFiveR37
