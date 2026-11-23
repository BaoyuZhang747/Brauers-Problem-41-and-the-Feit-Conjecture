import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Two positive dimension identities force an integral decomposition matrix
to be a permutation. Applications must construct their actual multiplicities
and prove both identities; neither is an original Hecke input. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.PositiveDecompositionRigidityR27

variable {I J : Type*} [Fintype I] [Fintype J]
  (D : I → J → ℕ) (g : I → ℕ) (s : J → ℕ)
  (hg : ∀ i, 0 < g i) (hs : ∀ j, 0 < s j)
  (hrow : ∀ i, g i = ∑ j, D i j * s j)
  (hcol : ∀ j, s j = ∑ i, D i j * g i)

include hg hs hrow hcol

theorem entry_eq_one_and_dimensions_eq (i : I) (j : J) (hij : 0 < D i j) :
    D i j = 1 ∧ g i = s j := by
  have hrowle : D i j * s j ≤ g i := by
    rw [hrow i]
    exact Finset.single_le_sum (f := fun j => D i j * s j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hcolle : D i j * g i ≤ s j := by
    rw [hcol j]
    exact Finset.single_le_sum (f := fun i => D i j * g i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsg : s j ≤ g i := (Nat.le_mul_of_pos_left (s j) hij).trans hrowle
  have hgs : g i ≤ s j := (Nat.le_mul_of_pos_left (g i) hij).trans hcolle
  have he : g i = s j := Nat.le_antisymm hgs hsg
  have hle : D i j ≤ 1 := Nat.le_of_mul_le_mul_right
    (show D i j * s j ≤ 1 * s j by simpa only [one_mul, he] using hrowle) (hs j)
  exact ⟨Nat.le_antisymm hle (Nat.succ_le_of_lt hij), he⟩

theorem unique_positive_each_row (i : I) : ∃! j, 0 < D i j := by
  classical
  have hsum : 0 < ∑ j, D i j * s j := by rw [← hrow i]; exact hg i
  obtain ⟨j, _, hj⟩ := Finset.sum_pos_iff.mp hsum
  have hij : 0 < D i j := Nat.pos_of_mul_pos_right hj
  refine ⟨j, hij, ?_⟩
  intro k hik
  by_contra hkj
  have hk := entry_eq_one_and_dimensions_eq D g s hg hs hrow hcol i k hik
  have hj' := entry_eq_one_and_dimensions_eq D g s hg hs hrow hcol i j hij
  have hle : g i + g i ≤ g i := calc
    g i + g i = D i k * s k + D i j * s j := by
      rw [hk.1, hj'.1, one_mul, one_mul, ← hk.2, ← hj'.2]
    _ ≤ ∑ j, D i j * s j := Finset.add_le_sum (f := fun j => D i j * s j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k) (Finset.mem_univ j) hkj
    _ = g i := (hrow i).symm
  have hz : g i ≤ 0 := Nat.le_of_add_le_add_left
    (show g i + g i ≤ g i + 0 by simpa only [Nat.add_zero] using hle)
  exact Nat.not_le_of_gt (hg i) hz

theorem exists_equiv_of_dimension_identities :
    ∃ e : I ≃ J, (∀ i j, D i j = if e i = j then 1 else 0) ∧
      ∀ i, g i = s (e i) := by
  classical
  have hr := unique_positive_each_row D g s hg hs hrow hcol
  have hc := unique_positive_each_row (fun j i => D i j) s g hs hg hcol hrow
  let f : I → J := fun i => (hr i).choose
  have hf (i : I) : 0 < D i (f i) := (hr i).choose_spec.1
  have hbij : Function.Bijective f := by
    constructor
    · intro i i' he
      apply (hc (f i)).unique (hf i)
      rw [he]
      exact hf i'
    · intro j
      obtain ⟨i, hi, _⟩ := hc j
      exact ⟨i, (hr i).unique (hf i) hi⟩
  let e : I ≃ J := Equiv.ofBijective f hbij
  refine ⟨e, ?_, ?_⟩
  · intro i j
    by_cases he : e i = j
    · rw [if_pos he, ← he]
      exact (entry_eq_one_and_dimensions_eq D g s hg hs hrow hcol i (f i) (hf i)).1
    · rw [if_neg he]
      by_contra hn
      have hp : 0 < D i j := Nat.pos_of_ne_zero hn
      exact he ((hr i).unique (hf i) hp)
  · intro i
    exact (entry_eq_one_and_dimensions_eq D g s hg hs hrow hcol i (f i) (hf i)).2

end Feit.PositiveDecompositionRigidityR27
