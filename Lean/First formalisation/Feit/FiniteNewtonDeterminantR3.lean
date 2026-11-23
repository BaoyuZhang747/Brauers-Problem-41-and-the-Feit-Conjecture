import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.Algebra.Rat

/-! The finite Newton recursion and Jacobi--Trudi expression after an actual
power-sum substitution. These are explicit rational algebra expressions, not
a supplied Schur family or character family. Macdonald I.2 (2.11),(2.14') and
I.3 (3.4) provide the conventional interpretation; no published input is used
in the construction or its naturality and weighted-homogeneity proofs. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteNewtonDeterminantR3

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- H0=1 and Hr=(1/r) sum_(i=1..r) Pi H_(r-i), with rational division. -/
def complete (P : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : ℚ)⁻¹ •
      ∑ i : Fin (n + 1), P (i.val + 1) * complete P (n - i.val)
termination_by n => n
decreasing_by omega

@[simp] theorem complete_zero (P : ℕ → A) : complete P 0 = 1 := by
  rw [complete]

theorem complete_succ (P : ℕ → A) (n : ℕ) :
    complete P (n + 1) = ((n + 1 : ℕ) : ℚ)⁻¹ •
      ∑ i : Fin (n + 1), P (i.val + 1) * complete P (n - i.val) := by
  rw [complete]

/-- The recursion only uses the specified positive power sums. -/
theorem complete_congr (P Q : ℕ → A) (n : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n → P i = Q i) : complete P n = complete Q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [complete_zero, complete_zero]
    | succ n =>
      rw [complete_succ, complete_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [h (i.val + 1) (by omega) (by omega)]
      congr 1
      apply ih (n - i.val) (by omega)
      intro j hj hjn
      exact h j hj (by omega)

variable {B : Type*} [CommRing B] [Algebra ℚ B]

theorem map_complete (f : A →ₐ[ℚ] B) (P : ℕ → A) (n : ℕ) :
    f (complete P n) = complete (fun i => f (P i)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [complete_zero, map_one]
    | succ n =>
      rw [complete_succ, map_smul, map_sum, complete_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, ih (n - i.val) (by omega)]

/-- Signed-index convention, including the essential negative zero entries. -/
def signedComplete (P : ℕ → A) (d : ℤ) : A :=
  if 0 ≤ d then complete P d.toNat else 0

@[simp] theorem signedComplete_natCast (P : ℕ → A) (n : ℕ) :
    signedComplete P (n : ℤ) = complete P n := by simp [signedComplete]

theorem signedComplete_of_neg (P : ℕ → A) (d : ℤ) (hd : d < 0) :
    signedComplete P d = 0 := by simp [signedComplete, not_le.mpr hd]

theorem map_signedComplete (f : A →ₐ[ℚ] B) (P : ℕ → A) (d : ℤ) :
    f (signedComplete P d) = signedComplete (fun i => f (P i)) d := by
  unfold signedComplete
  split_ifs
  · exact map_complete f P _
  · exact map_zero f

def matrix {r : ℕ} (P : ℕ → A) (μ : Fin r → ℕ) : Matrix (Fin r) (Fin r) A :=
  fun i j => signedComplete P ((μ i : ℤ) - (i.val : ℤ) + (j.val : ℤ))

def determinant {r : ℕ} (P : ℕ → A) (μ : Fin r → ℕ) : A :=
  Matrix.det (matrix P μ)

theorem map_determinant {r : ℕ} (f : A →ₐ[ℚ] B) (P : ℕ → A) (μ : Fin r → ℕ) :
    f (determinant P μ) = determinant (fun i => f (P i)) μ := by
  unfold determinant
  rw [AlgHom.map_det]
  congr 1
  exact funext fun i => funext fun j => map_signedComplete f P _

/-- A literal Young diagram supplies the rows; there is no labeling function. -/
def diagramExpression (P : ℕ → A) (μ : YoungDiagram) : A :=
  determinant P (fun i : Fin (μ.colLen 0) => μ.rowLen i.val)

theorem map_diagramExpression (f : A →ₐ[ℚ] B) (P : ℕ → A) (μ : YoungDiagram) :
    f (diagramExpression P μ) = diagramExpression (fun i => f (P i)) μ :=
  map_determinant f P _

section Weighted
open MvPolynomial
variable {σ : Type*} (w : σ → ℕ) (P : ℕ → MvPolynomial σ ℚ)
    (hP : ∀ i, (P i).IsWeightedHomogeneous w i)

include hP in
theorem complete_weighted (n : ℕ) : (complete P n).IsWeightedHomogeneous w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [complete_zero]; exact isWeightedHomogeneous_one ℚ w
    | succ n =>
      rw [complete_succ]
      apply (weightedHomogeneousSubmodule ℚ w (n + 1)).smul_mem
      apply IsWeightedHomogeneous.sum
      intro i _
      have hi := (hP (i.val + 1)).mul (ih (n - i.val) (by omega))
      convert hi using 1 <;> omega

include hP in
theorem signedComplete_weighted (d : ℤ) :
    (signedComplete P d).IsWeightedHomogeneous w d.toNat := by
  unfold signedComplete
  split_ifs
  · exact complete_weighted w P hP _
  · exact isWeightedHomogeneous_zero ℚ w _

include hP in
theorem determinant_weighted {r : ℕ} (μ : Fin r → ℕ) :
    (determinant P μ).IsWeightedHomogeneous w (∑ i, μ i) := by
  rw [determinant, Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro e _
  have hp : (∏ i, matrix P μ (e i) i).IsWeightedHomogeneous w (∑ i, μ i) := by
    by_cases hpos : ∀ i, 0 ≤ (μ (e i) : ℤ) - (e i).val + (i.val : ℤ)
    · have hsum : (∑ i, ((μ (e i) : ℤ) - (e i).val + (i.val : ℤ)).toNat) = ∑ i, μ i := by
        apply Int.ofNat_injective
        change ((∑ i, ((μ (e i) : ℤ) - (e i).val + (i.val : ℤ)).toNat : ℕ) : ℤ) =
          ((∑ i, μ i : ℕ) : ℤ)
        simp only [Nat.cast_sum]
        simp_rw [Int.toNat_of_nonneg (hpos _)]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Equiv.sum_comp e (fun i : Fin r => (μ i : ℤ)),
          Equiv.sum_comp e (fun i : Fin r => (i.val : ℤ))]
        ring
      rw [← hsum]
      exact IsWeightedHomogeneous.prod _ _ _ fun i _ => signedComplete_weighted w P hP _
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hz : ∏ j, matrix P μ (e j) j = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact signedComplete_of_neg P _ hi
      rw [hz]
      exact isWeightedHomogeneous_zero ℚ w _
  convert hp.C_mul ((Equiv.Perm.sign e : ℤ) : ℚ) using 1 <;> simp

end Weighted
end Feit.FiniteNewtonDeterminantR3
