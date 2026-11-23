import Feit.FiniteNewtonWeightedCoefficientsR3

/-! Scaling the j-th actual Newton power by c^j scales the resulting
Jacobi--Trudi expression by c to the number of cells. Negative signed-index
entries remain zero. This is a direct calculation, with no character input. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteNewtonScalarR6
open FiniteNewtonDeterminantR3

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem complete_scaled (P : ℕ → A) (c : A) (j : ℕ) :
    complete (fun k => c^k * P k) j = c^j * complete P j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp only [complete_zero, pow_zero, one_mul]
    | succ j =>
      rw [complete_succ, complete_succ, mul_smul_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (j-i.val) (by omega)]
      calc
        _ = (c^(i.val+1) * c^(j-i.val)) * (P (i.val+1) * complete P (j-i.val)) := by ring
        _ = _ := by rw [← pow_add, show i.val+1+(j-i.val)=j+1 by omega]

theorem signedComplete_scaled (P : ℕ → A) (c : A) (j : ℤ) :
    signedComplete (fun k => c^k * P k) j = c^j.toNat * signedComplete P j := by
  unfold signedComplete
  split_ifs
  · exact complete_scaled P c _
  · rw [mul_zero]

theorem determinant_scaled {r : ℕ} (P : ℕ → A) (c : A) (μ : Fin r → ℕ) :
    determinant (fun k => c^k * P k) μ = c^(∑ i, μ i) * determinant P μ := by
  classical
  rw [determinant, determinant, Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hp : (∏ i, matrix (fun k => c^k * P k) μ (s i) i) =
      c^(∑ i, μ i) * ∏ i, matrix P μ (s i) i := by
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
      simp only [matrix, signedComplete_scaled, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hsum]
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hz (Q : ℕ → A) : ∏ j, matrix Q μ (s j) j = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact signedComplete_of_neg Q _ hi
      rw [hz, hz, mul_zero]
  rw [hp]
  ring

theorem diagramExpression_scaled (P : ℕ → A) (c : A) (μ : YoungDiagram) :
    diagramExpression (fun k => c^k * P k) μ = c^μ.card * diagramExpression P μ := by
  simpa only [diagramExpression, ← PartitionJordanStringsR3.sum_lengths,
    PartitionJordanStringsR3.lengths] using
    determinant_scaled P c (fun i : Fin (μ.colLen 0) => μ.rowLen i.val)

end Feit.FiniteNewtonScalarR6
