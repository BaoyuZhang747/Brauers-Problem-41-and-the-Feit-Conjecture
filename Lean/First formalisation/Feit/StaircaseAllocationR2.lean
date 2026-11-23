import Feit.StaircaseYoungDiagramsR2
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The staircase allocation argument for actual contained Young diagrams.
The two Fin k families enumerate the k large and k small copies; componentwise
transpose sums are zero-padded functions. Equal total size, the vanishing last
part, and the removal allocation are conclusions derived from the hypotheses.
In fact containment suffices: the source vertical-strip assumption is redundant. -/

namespace Feit.StaircaseYoungDiagramsR2

open scoped BigOperators

/-- Literal componentwise sum of the transposes of the two families. -/
def transposeSum {k : ℕ} (σ τ : Fin k → YoungDiagram) (i : ℕ) : ℕ :=
  (∑ j, (σ j).transpose.rowLen i) + ∑ j, (τ j).transpose.rowLen i

/-- The target as the sum of actual residual and small staircase partitions. -/
def targetParts (a b k i : ℕ) : ℕ :=
  k * (residual a).transpose.rowLen i + k * (staircase b).transpose.rowLen i

/-- The manuscript's (d₁,...,dₐ₋₁), in zero-based coordinates and padded by zero. -/
def sourceParts (a b k i : ℕ) : ℕ :=
  if i < a - 1 then
    if i < b then k * (a + b - 2 * i) else k * (a - i)
  else 0

theorem targetParts_eq_sourceParts {a b : ℕ} (hba : b < a) (k : ℕ) :
    targetParts a b k = sourceParts a b k := by
  funext i
  unfold targetParts sourceParts
  simp only [residual_transpose_rowLen, staircase_transpose, staircase_rowLen]
  by_cases hi : i < a - 1
  · have hi' : i + 1 < a := by omega
    simp only [if_pos hi, if_pos hi']
    by_cases hib : i < b
    · rw [if_pos hib, ← Nat.mul_add]
      congr 1
      omega
    · simp only [if_neg hib]
      have hb : b - i = 0 := by omega
      simp only [hb, Nat.mul_zero, Nat.add_zero]
  · have hi' : ¬ i + 1 < a := by omega
    have hb : b - i = 0 := by omega
    simp only [if_neg hi, if_neg hi', hb, Nat.mul_zero, Nat.add_zero]

theorem transposeSum_antitone {k : ℕ} (σ τ : Fin k → YoungDiagram) :
    Antitone (transposeSum σ τ) := by
  intro i j hij
  exact Nat.add_le_add
    (Finset.sum_le_sum fun s _ => YoungDiagram.rowLen_anti _ i j hij)
    (Finset.sum_le_sum fun s _ => YoungDiagram.rowLen_anti _ i j hij)

theorem sum_transposeSum_eq_card {a b k : ℕ} (hba : b ≤ a)
    (σ τ : Fin k → YoungDiagram)
    (hσ : ∀ j, σ j ≤ staircase a) (hτ : ∀ j, τ j ≤ staircase b) :
    (∑ i ∈ Finset.range a, transposeSum σ τ i) =
      (∑ j, (σ j).card) + ∑ j, (τ j).card := by
  simp only [transposeSum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.range a) (t := Finset.univ),
    Finset.sum_comm (s := Finset.range a) (t := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun j _ =>
      (columns_card_of_le_staircase (hσ j) le_rfl).symm
  · exact Finset.sum_congr rfl fun j _ =>
      (columns_card_of_le_staircase (hτ j) hba).symm

theorem sum_targetParts_eq_card {a b : ℕ} (hba : b < a) (k : ℕ) :
    (∑ i ∈ Finset.range (a - 1), targetParts a b k i) =
      k * (residual a).card + k * (staircase b).card := by
  simp only [targetParts, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← residual_columns_card,
    ← columns_card_of_le_staircase (σ := staircase b) le_rfl (show b ≤ a - 1 by omega)]

theorem total_card_add_removals {a b k : ℕ} (σ τ : Fin k → YoungDiagram)
    (hσ : ∀ j, σ j ≤ staircase a) (hτ : ∀ j, τ j ≤ staircase b) :
    ((∑ j, (σ j).card) + ∑ j, (τ j).card) +
      ((∑ j, removed (staircase a) (σ j)) + ∑ j, removed (staircase b) (τ j)) =
      k * (staircase a).card + k * (staircase b).card := by
  have h₁ := congrArg (fun f : Fin k → ℕ => ∑ j, f j)
    (funext fun j => card_add_removed (hσ j))
  have h₂ := congrArg (fun f : Fin k → ℕ => ∑ j, f j)
    (funext fun j => card_add_removed (hτ j))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] at h₁ h₂
  omega

theorem equal_total_size {a b k : ℕ} (hba : b < a)
    (σ τ : Fin k → YoungDiagram)
    (hσ : ∀ j, σ j ≤ staircase a) (hτ : ∀ j, τ j ≤ staircase b)
    (hbudget : (∑ j, removed (staircase a) (σ j)) +
      ∑ j, removed (staircase b) (τ j) = k) :
    (∑ i ∈ Finset.range a, transposeSum σ τ i) =
      ∑ i ∈ Finset.range (a - 1), targetParts a b k i := by
  rw [sum_transposeSum_eq_card hba.le σ τ hσ hτ, sum_targetParts_eq_card hba]
  have htot := total_card_add_removals σ τ hσ hτ
  rw [hbudget] at htot
  have hres := congrArg (fun n => k * n) (residual_card_add_one a (by omega))
  rw [Nat.mul_add, Nat.mul_one] at hres
  omega

theorem removal_budget_allocation {k : ℕ} (e f : Fin k → ℕ)
    (he : ∀ j, 1 ≤ e j) (hbudget : (∑ j, e j) + ∑ j, f j = k) :
    (∀ j, e j = 1) ∧ (∀ j, f j = 0) := by
  have hsplit : (∑ j, e j) = (∑ j, (e j - 1)) + k := by
    calc
      (∑ j, e j) = ∑ j, ((e j - 1) + 1) :=
        Finset.sum_congr rfl fun j _ => by have := he j; omega
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one]
  have hs : (∑ j, (e j - 1)) = 0 := by omega
  have ht : (∑ j, f j) = 0 := by omega
  constructor
  · intro j
    have h := Finset.single_le_sum (fun s _ => Nat.zero_le (e s - 1))
      (Finset.mem_univ j)
    rw [hs] at h
    have := he j
    omega
  · intro j
    have h := Finset.single_le_sum (fun s _ => Nat.zero_le (f s)) (Finset.mem_univ j)
    rw [ht] at h
    omega

theorem first_corner_absent_of_last_part_zero {a k : ℕ}
    (σ τ : Fin k → YoungDiagram) (hzero : transposeSum σ τ (a - 1) = 0)
    (j : Fin k) : (0, a - 1) ∉ σ j := by
  have h := Finset.single_le_sum
    (fun s _ => Nat.zero_le ((σ s).transpose.rowLen (a - 1))) (Finset.mem_univ j)
  unfold transposeSum at hzero
  have hj : (σ j).transpose.rowLen (a - 1) = 0 := by omega
  rw [YoungDiagram.rowLen_transpose] at hj
  rw [YoungDiagram.mem_iff_lt_colLen, hj]
  omega

theorem removal_pos_of_first_corner_absent {a : ℕ} (ha : 0 < a)
    (σ : YoungDiagram) (habs : (0, a - 1) ∉ σ) :
    1 ≤ removed (staircase a) σ := by
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  refine ⟨(0, a - 1), Finset.mem_sdiff.mpr ⟨?_, habs⟩⟩
  rw [YoungDiagram.mem_cells, mem_staircase]
  omega

theorem eq_residual_of_one_removal {a : ℕ} (ha : 0 < a) (σ : YoungDiagram)
    (hσ : σ ≤ staircase a) (habs : (0, a - 1) ∉ σ)
    (he : removed (staircase a) σ = 1) : σ = residual a := by
  have hcorner : (0, a - 1) ∈ (staircase a).cells \ σ.cells := by
    refine Finset.mem_sdiff.mpr ⟨?_, habs⟩
    rw [YoungDiagram.mem_cells, mem_staircase]
    omega
  have hdiff : (staircase a).cells \ σ.cells = {(0, a - 1)} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hcorner)
    simpa only [removed, Finset.card_singleton] using Nat.le_of_eq he
  apply SetLike.ext
  rintro ⟨i, j⟩
  have hx := Finset.ext_iff.mp hdiff (i, j)
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_staircase,
    Finset.mem_singleton, Prod.mk.injEq] at hx
  rw [mem_residual]
  constructor
  · intro hs
    have hs' := (mem_staircase a i j).mp (hσ hs)
    have hn : ¬ (i = 0 ∧ j = a - 1) := fun hc => (hx.mpr hc).2 hs
    omega
  · intro hs
    by_contra hn
    have hc := hx.mp ⟨hs.1, hn⟩
    omega

theorem eq_of_zero_removal {Λ σ : YoungDiagram} (hσ : σ ≤ Λ)
    (he : removed Λ σ = 0) : σ = Λ := by
  have hc := card_add_removed hσ
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le hσ
  change Λ.card ≤ σ.card
  omega

/-- The allocation follows from containment alone, with no assumed vanishing
tail or removal allocation. It identifies the actual residual diagrams. -/
theorem allocation_of_containment {a b k : ℕ} (hba : b < a)
    (σ τ : Fin k → YoungDiagram)
    (hσ : ∀ j, σ j ≤ staircase a) (hτ : ∀ j, τ j ≤ staircase b)
    (hbudget : (∑ j, removed (staircase a) (σ j)) +
      ∑ j, removed (staircase b) (τ j) = k)
    (hdom : DominatesParts (transposeSum σ τ) (sourceParts a b k)) :
    (∀ j, removed (staircase a) (σ j) = 1 ∧ σ j = residual a) ∧
      (∀ j, removed (staircase b) (τ j) = 0 ∧ τ j = staircase b) := by
  have ha : 0 < a := by omega
  rw [← targetParts_eq_sourceParts hba] at hdom
  have hz := last_part_zero_of_equal_size_and_dominance
    (transposeSum σ τ) (targetParts a b k) a ha
    (equal_total_size hba σ τ hσ hτ hbudget) hdom
  have habs := first_corner_absent_of_last_part_zero σ τ hz
  have hall := removal_budget_allocation
    (fun j => removed (staircase a) (σ j)) (fun j => removed (staircase b) (τ j))
    (fun j => removal_pos_of_first_corner_absent ha (σ j) (habs j)) hbudget
  exact ⟨fun j => ⟨hall.1 j, eq_residual_of_one_removal ha (σ j) (hσ j) (habs j) (hall.1 j)⟩,
    fun j => ⟨hall.2 j, eq_of_zero_removal (hτ j) (hall.2 j)⟩⟩

theorem transposeSum_residual_staircase {a b : ℕ} (hba : b < a) (k : ℕ) :
    transposeSum (fun _ : Fin k => residual a) (fun _ : Fin k => staircase b) =
      sourceParts a b k := by
  rw [← targetParts_eq_sourceParts hba]
  funext i
  simp only [transposeSum, targetParts, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul]

end Feit.StaircaseYoungDiagramsR2
