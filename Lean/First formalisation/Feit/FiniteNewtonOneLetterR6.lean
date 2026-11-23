import Feit.FiniteNewtonDeterminantR3
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The constant and linear coefficients of the literal Newton expression
after adjoining one letter.  The power sum in degree j is C(P j) + X^j.
The linear coefficient is derived from the Newton recursion, without a
branching or coefficient-support input. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteNewtonOneLetterR6
open FiniteNewtonDeterminantR3 Polynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def oneLetter (P : ℕ → A) (j : ℕ) : A[X] := C (P j) + X ^ j

theorem complete_newton (P : ℕ → A) (n : ℕ) :
    (n : ℚ) • complete P n =
      ∑ i : Fin n, P (i.val + 1) * complete P (n - i.val - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [complete_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    omega

theorem complete_coeff_zero (P : ℕ → A) (n : ℕ) :
    (complete (oneLetter P) n).coeff 0 = complete P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [complete_succ, coeff_smul, finsetSum_coeff, complete_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_coeff_zero, ih (n - i.val) (by omega)]
      simp [oneLetter]

theorem complete_coeff_one (P : ℕ → A) (n : ℕ) :
    (complete (oneLetter P) n).coeff 1 =
      if n = 0 then 0 else complete P (n - 1) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [Polynomial.coeff_one]
    | succ n =>
      rw [complete_succ, coeff_smul, finsetSum_coeff]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hsplit :
          (∑ i : Fin (n+1),
            ((oneLetter P (i.val+1) * complete (oneLetter P) (n-i.val)).coeff 1)) =
          complete P n + (n : ℚ) • complete P n := by
        simp_rw [mul_coeff_one, complete_coeff_zero, oneLetter, coeff_add,
          coeff_C, coeff_X_pow]
        simp only [one_ne_zero, ↓reduceIte, zero_add]
        have hz (i : Fin (n+1)) : ¬ 0 = i.val+1 := by omega
        simp only [hz, ↓reduceIte, add_zero]
        rw [Finset.sum_add_distrib]
        have hfirst : (∑ i : Fin (n+1), (if 1 = i.val+1 then (1:A) else 0) *
            complete P (n-i.val)) = complete P n := by
          rw [Finset.sum_eq_single (0 : Fin (n+1))]
          · simp
          · intro i _ hi
            simp [hi]
          · simp
        rw [hfirst]
        conv_lhs => rw [add_comm]
        apply congrArg (fun z : A => complete P n + z)
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Nat.sub_self, complete_zero, coeff_one,
          one_ne_zero, ↓reduceIte, mul_zero, add_zero]
        rw [complete_newton]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.val_castSucc]
        rw [ih (n-i.val) (by omega), if_neg (by omega)]
      rw [hsplit]
      rw [show complete P n + (n : ℚ) • complete P n =
        (1 + (n : ℚ)) • complete P n by rw [add_smul, one_smul]]
      rw [smul_smul]
      have hnum : (1 : ℚ) + n = (n+1 : ℕ) := by push_cast; ring
      rw [hnum, inv_mul_cancel₀ (by positivity), one_smul]

theorem signedComplete_coeff_zero (P : ℕ → A) (d : ℤ) :
    (signedComplete (oneLetter P) d).coeff 0 = signedComplete P d := by
  unfold signedComplete
  split_ifs <;> simp [complete_coeff_zero]

theorem signedComplete_coeff_one (P : ℕ → A) (d : ℤ) :
    (signedComplete (oneLetter P) d).coeff 1 = signedComplete P (d-1) := by
  unfold signedComplete
  split_ifs with hd hd1 hd1
  · rw [complete_coeff_one, if_neg (by omega)]
    congr 1
    omega
  · have : d = 0 := by omega
    subst d
    simp [Polynomial.coeff_one]
  · omega
  · simp

end Feit.FiniteNewtonOneLetterR6
