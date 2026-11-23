import Feit.FiniteNewtonOneLetterR6

/-! Full one-letter convolution for the actual finite Newton recursion.
The candidate geometric convolution is proved to satisfy the same Newton
equations, and uniqueness follows by induction. No branching identity or
coefficient support is supplied as an input. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteNewtonOneLetterFullR6
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 Polynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def letterComplete (P : ℕ → A) : ℕ → A[X]
  | 0 => 1
  | n+1 => C (complete P (n+1)) + X * letterComplete P n

@[simp] theorem letterComplete_zero (P : ℕ → A) : letterComplete P 0 = 1 := rfl

theorem letterComplete_succ (P : ℕ → A) (n : ℕ) :
    letterComplete P (n+1) = C (complete P (n+1)) + X * letterComplete P n := rfl

theorem constant_newton (P : ℕ → A) (n : ℕ) :
    (n : ℚ) • C (complete P n) =
      ∑ i : Fin n, C (P (i.val+1)) * C (complete P (n-i.val-1)) := by
  have h := congrArg (Polynomial.CAlgHom : A →ₐ[ℚ] A[X]) (complete_newton P n)
  simpa only [map_smul, map_sum, map_mul, CAlgHom_apply] using h

theorem letterComplete_newton (P : ℕ → A) (n : ℕ) :
    (n : ℚ) • letterComplete P n =
      ∑ i : Fin n, oneLetter P (i.val+1) * letterComplete P (n-i.val-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let SP := ∑ i : Fin n, C (P (i.val+1)) * letterComplete P (n-i.val-1)
    let SX := ∑ i : Fin n, (X : A[X])^(i.val+1) * letterComplete P (n-i.val-1)
    have hi : (n : ℚ) • letterComplete P n = SP+SX := by
      simpa only [SP, SX, oneLetter, add_mul, Finset.sum_add_distrib] using ih
    have hrec (i : Fin n) : letterComplete P (n-i.val) =
        C (complete P (n-i.val)) + X * letterComplete P (n-i.val-1) := by
      have hn : n-i.val = (n-i.val-1)+1 := by omega
      conv_lhs => rw [hn, letterComplete_succ]
      rw [← hn]
    have hc : ((n+1 : ℕ) : ℚ) • C (complete P (n+1)) =
        (∑ i : Fin n, C (P (i.val+1)) * C (complete P (n-i.val))) + C (P (n+1)) := by
      have hc := constant_newton P (n+1)
      rw [Fin.sum_univ_castSucc] at hc
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left,
        Nat.sub_self, complete_zero, map_one, mul_one] at hc
      convert hc using 1
      apply congrArg (fun z => z + C (P (n+1)))
      apply Finset.sum_congr rfl
      intro i _
      congr 3
      omega
    have hP : (∑ i : Fin (n+1), C (P (i.val+1)) * letterComplete P (n-i.val)) =
        ((n+1 : ℕ) : ℚ) • C (complete P (n+1)) + X*SP := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self,
        letterComplete_zero, mul_one]
      simp_rw [hrec, mul_add]
      rw [Finset.sum_add_distrib, hc]
      have hm : (∑ i : Fin n, C (P (i.val+1)) *
          (X * letterComplete P (n-i.val-1))) = X*SP := by
        dsimp only [SP]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hm]
      ring
    have hX : (∑ i : Fin (n+1), (X : A[X])^(i.val+1) * letterComplete P (n-i.val)) =
        X * letterComplete P n + X*SX := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_add, pow_one, Nat.sub_zero, Fin.val_succ]
      dsimp only [SX]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show n-(i.val+1) = n-i.val-1 by omega, pow_succ]
      ring
    have hindex (i : Fin (n+1)) : n+1-i.val-1 = n-i.val := by omega
    simp_rw [hindex]
    rw [letterComplete_succ]
    symm
    calc
      _ = (∑ i : Fin (n+1), C (P (i.val+1)) * letterComplete P (n-i.val)) +
          ∑ i : Fin (n+1), (X : A[X])^(i.val+1) * letterComplete P (n-i.val) := by
        simp only [oneLetter, add_mul, Finset.sum_add_distrib]
      _ = ((n+1 : ℕ) : ℚ) • C (complete P (n+1)) + X*(SP+SX) +
          X*letterComplete P n := by rw [hP, hX]; ring
      _ = _ := by
        rw [← hi, mul_smul_comm, smul_add]
        simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel

theorem complete_eq_letterComplete (P : ℕ → A) (n : ℕ) :
    complete (oneLetter P) n = letterComplete P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [complete_succ]
      have hs : (∑ i : Fin (n+1), oneLetter P (i.val+1) * complete (oneLetter P) (n-i.val)) =
          ((n+1 : ℕ) : ℚ) • letterComplete P (n+1) := by
        rw [letterComplete_newton]
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (n-i.val) (by omega)]
        congr 2
        omega
      rw [hs, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem complete_oneLetter_succ (P : ℕ → A) (n : ℕ) :
    complete (oneLetter P) (n+1) =
      C (complete P (n+1)) + X * complete (oneLetter P) n := by
  simp only [complete_eq_letterComplete, letterComplete_succ]

theorem complete_oneLetter_sum (P : ℕ → A) (n : ℕ) :
    complete (oneLetter P) n =
      ∑ i : Fin (n+1), C (complete P (n-i.val)) * X^i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [complete_oneLetter_succ, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show n+1-(i.val+1)=n-i.val by omega, pow_succ]
    ring

theorem complete_oneLetter_coeff (P : ℕ → A) (n i : ℕ) :
    (complete (oneLetter P) n).coeff i =
      if i≤n then complete P (n-i) else 0 := by
  classical
  rw [complete_oneLetter_sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hi : i≤n
  · rw [if_pos hi, Finset.sum_eq_single (⟨i, by omega⟩ : Fin (n+1))]
    · simp
    · intro j _ hj
      have hji : i ≠ j.val := by intro h; exact hj (Fin.ext h.symm)
      simp [hji]
    · simp
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j _
    have hji : i ≠ j.val := by have := j.isLt; omega
    simp [hji]

theorem signedComplete_oneLetter_coeff (P : ℕ → A) (d : ℤ) (i : ℕ) :
    (signedComplete (oneLetter P) d).coeff i = signedComplete P (d-i) := by
  unfold signedComplete
  split_ifs with hd hdi hdi
  · rw [complete_oneLetter_coeff, if_pos (by omega)]
    congr 1
    omega
  · rw [complete_oneLetter_coeff, if_neg (by omega)]
  · omega
  · simp

end Feit.FiniteNewtonOneLetterFullR6
