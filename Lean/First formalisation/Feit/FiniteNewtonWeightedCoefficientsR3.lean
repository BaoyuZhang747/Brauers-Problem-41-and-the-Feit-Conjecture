import Feit.FiniteNewtonDeterminantR3
import Feit.PartitionJordanStringsR3

/-! Weighted degrees for the actual Newton recursion and Jacobi--Trudi
determinant with coefficients in any rational algebra. A power indexed by j
may have degree e*j, as required for a genuine dual Frobenius orbit of degree
e. This is a proof about the existing explicit recursion and determinant;
neither a symmetric-function basis nor a character formula is assumed.

The conventional formulas are Macdonald (1995), I.2 (2.11),(2.14') and I.3
(3.4). They are background for the definitions already implemented in
FiniteNewtonDeterminantR3, not new mathematical inputs. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteNewtonWeightedCoefficientsR3
open MvPolynomial FiniteNewtonDeterminantR3

variable {R σ : Type*} [CommRing R] [Algebra ℚ R]
    (w : σ → ℕ) (e : ℕ) (P : ℕ → MvPolynomial σ R)
    (hP : ∀ j, (P j).IsWeightedHomogeneous w (e * j))

include hP in
theorem complete_weighted (j : ℕ) :
    (complete P j).IsWeightedHomogeneous w (e * j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa using isWeightedHomogeneous_one R w
    | succ j =>
      rw [complete_succ]
      apply ((weightedHomogeneousSubmodule R w (e * (j + 1))).restrictScalars ℚ).smul_mem
      apply IsWeightedHomogeneous.sum
      intro i _
      have hi := (hP (i.val + 1)).mul (ih (j - i.val) (by omega))
      convert hi using 1
      rw [← Nat.mul_add]
      congr 1
      omega

include hP in
theorem signedComplete_weighted (j : ℤ) :
    (signedComplete P j).IsWeightedHomogeneous w (e * j.toNat) := by
  unfold signedComplete
  split_ifs
  · exact complete_weighted w e P hP _
  · exact isWeightedHomogeneous_zero R w _

include hP in
theorem determinant_weighted {r : ℕ} (μ : Fin r → ℕ) :
    (determinant P μ).IsWeightedHomogeneous w (e * ∑ i, μ i) := by
  rw [determinant, Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro s _
  have hp : (∏ i, matrix P μ (s i) i).IsWeightedHomogeneous w (e * ∑ i, μ i) := by
    by_cases hpos : ∀ i, 0 ≤ (μ (s i) : ℤ) - (s i).val + (i.val : ℤ)
    · have hsum : (∑ i, ((μ (s i) : ℤ) - (s i).val + (i.val : ℤ)).toNat) =
          ∑ i, μ i := by
        apply Int.ofNat_injective
        change ((∑ i, ((μ (s i) : ℤ) - (s i).val + (i.val : ℤ)).toNat : ℕ) : ℤ) =
          ((∑ i, μ i : ℕ) : ℤ)
        simp only [Nat.cast_sum]
        simp_rw [Int.toNat_of_nonneg (hpos _)]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Equiv.sum_comp s (fun i : Fin r => (μ i : ℤ)),
          Equiv.sum_comp s (fun i : Fin r => (i.val : ℤ))]
        ring
      rw [← hsum, Finset.mul_sum]
      exact IsWeightedHomogeneous.prod _ _ _ fun i _ =>
        signedComplete_weighted w e P hP _
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hz : ∏ j, matrix P μ (s j) j = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact signedComplete_of_neg P _ hi
      rw [hz]
      exact isWeightedHomogeneous_zero R w _
  convert hp.C_mul ((Equiv.Perm.sign s : ℤ) : R) using 1 <;> simp

include hP in
theorem diagramExpression_weighted (μ : YoungDiagram) :
    (diagramExpression P μ).IsWeightedHomogeneous w (e * μ.card) := by
  simpa only [diagramExpression, ← PartitionJordanStringsR3.sum_lengths,
    PartitionJordanStringsR3.lengths] using
    determinant_weighted w e P hP
      (fun i : Fin (μ.colLen 0) => μ.rowLen i.val)

end Feit.FiniteNewtonWeightedCoefficientsR3
