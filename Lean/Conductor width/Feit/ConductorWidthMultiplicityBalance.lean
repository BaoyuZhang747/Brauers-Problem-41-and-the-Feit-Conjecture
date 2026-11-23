import Feit.ConductorWidthBasic

/-! Integer multiplicities with the minimal second moment have a unique
small entry. Applied to the central decomposition of the actual Weil module,
this identifies its degree-q(q-1) constituent without a trace-sign formula. -/
noncomputable section
open scoped BigOperators
namespace Feit.ConductorWidth

private theorem integer_gap_nonneg (z : ℤ) : 0 ≤ z * (z - 1) := by
  by_cases hz : z ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem unique_small_multiplicity {I : Type*} [Fintype I]
    (x : I → ℤ) (a : ℤ)
    (hs : ∑ i, x i = (Fintype.card I : ℤ) * a + Fintype.card I - 1)
    (hsq : ∑ i, (x i) ^ 2 = (Fintype.card I : ℤ) * a ^ 2 +
      (Fintype.card I - 1) * (2 * a + 1)) :
    ∃ i : I, x i = a ∧ ∀ j : I, j ≠ i → x j = a + 1 := by
  classical
  have hz : ∑ i, (x i - a) * (x i - a - 1) = 0 := by
    calc
      _ = ∑ i, ((x i)^2 - (2*a+1)*x i + (a^2+a)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsq, hs]
        ring
  have hall (i : I) : x i = a ∨ x i = a + 1 := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset I)) => integer_gap_nonneg (x i-a))).mp hz i
      (Finset.mem_univ i)
    rcases mul_eq_zero.mp he with he | he <;> omega
  have hi : ∃ i : I, x i = a := by
    by_contra! hi
    have he : x = fun _ => a + 1 := funext fun i => (hall i).resolve_left (hi i)
    rw [he] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, hi, ?_⟩
  have hd : ∑ j, (a + 1 - x j) = 1 := by
    rw [Finset.sum_sub_distrib, hs]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have herase : ∑ j ∈ (Finset.univ : Finset I).erase i, (a + 1 - x j) = 0 := by
    have he := Finset.sum_erase_add Finset.univ (fun j => a + 1 - x j) (Finset.mem_univ i)
    rw [hi, hd] at he
    linarith
  intro j hj
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ (Finset.univ : Finset I).erase i) => show 0 ≤ a + 1 - x k by
      rcases hall k with h | h <;> omega)).mp herase j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  omega

end Feit.ConductorWidth
