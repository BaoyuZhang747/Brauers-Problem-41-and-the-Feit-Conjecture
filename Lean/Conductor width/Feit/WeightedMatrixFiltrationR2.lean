import Feit.MatrixWeightTracePairingR2
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Lean.Elab.Tactic.Omega

/-! The concrete decreasing filtration by matrix weight differences.
Multiplication adds filtration indices. Positive filtration matrices are
nilpotent by an actual bound on the finite set of weights. No piece is
asserted to be a two-sided ideal of the full matrix algebra. -/

noncomputable section
namespace Feit.WeightedMatrixFiltrationR2

variable (K : Type*) {n : Type*} [Field K]

def filtration (w : n → ℤ) (a : ℤ) : Submodule K (Matrix n n K) where
  carrier := {x | ∀ i j, w i - w j < a → x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j hij
    simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  smul_mem' := by
    intro c x hx i j hij
    simp only [Matrix.smul_apply, hx i j hij, smul_zero]

variable {K}

@[simp] theorem mem_filtration (w : n → ℤ) (a : ℤ) (x : Matrix n n K) :
    x ∈ filtration K w a ↔ ∀ i j, w i - w j < a → x i j = 0 := Iff.rfl

theorem filtration_antitone (w : n → ℤ) {a b : ℤ} (hab : a ≤ b) :
    filtration K w b ≤ filtration K w a := by
  intro x hx i j hij
  exact hx i j (lt_of_lt_of_le hij hab)

theorem grade_le_filtration (w : n → ℤ) (a b : ℤ) (hab : a ≤ b) :
    MatrixWeightTracePairingR2.grade K w b ≤ filtration K w a := by
  intro x hx i j hij
  exact hx i j (by omega)

variable [Fintype n]

theorem mul_mem_filtration (w : n → ℤ) (a b : ℤ) (x y : Matrix n n K)
    (hx : x ∈ filtration K w a) (hy : y ∈ filtration K w b) :
    x * y ∈ filtration K w (a + b) := by
  intro i k hik
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : w i - w j < a
  · simp only [hx i j hij, zero_mul]
  · have hjk : w j - w k < b := by omega
    simp only [hy j k hjk, mul_zero]

variable [DecidableEq n]

omit [Fintype n] in
theorem one_mem_zero_filtration (w : n → ℤ) : (1 : Matrix n n K) ∈ filtration K w 0 := by
  intro i j hij
  have hne : i ≠ j := by rintro rfl; omega
  simp [hne]

theorem pow_mem_filtration (w : n → ℤ) (a : ℤ) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) (k : ℕ) :
    x ^ k ∈ filtration K w ((k : ℤ) * a) := by
  induction k with
  | zero => simpa using one_mem_zero_filtration (K := K) w
  | succ k ih =>
      simpa only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
        mul_mem_filtration w ((k : ℤ) * a) a (x ^ k) x ih hx

/-- A finite bound that also handles an empty matrix index type. -/
def weightBound (w : n → ℤ) : ℕ := Finset.univ.sup fun i => (w i).natAbs

omit [DecidableEq n] in
theorem weight_natAbs_le (w : n → ℤ) (i : n) : (w i).natAbs ≤ weightBound w :=
  Finset.le_sup (f := fun j => (w j).natAbs) (Finset.mem_univ i)

omit [DecidableEq n] in
theorem weight_difference_le (w : n → ℤ) (i j : n) :
    w i - w j ≤ 2 * (weightBound w : ℤ) := by
  have hi := weight_natAbs_le w i
  have hj := weight_natAbs_le w j
  have hi' : w i ≤ ((w i).natAbs : ℤ) := Int.le_natAbs
  have hj' : -w j ≤ ((w j).natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs : -w j ≤ ((-w j).natAbs : ℤ))
  omega

omit [DecidableEq n] in
theorem eq_zero_of_mem_above_bound (w : n → ℤ) (a : ℤ)
    (ha : 2 * (weightBound w : ℤ) < a) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) : x = 0 := by
  ext i j
  exact hx i j (lt_of_le_of_lt (weight_difference_le w i j) ha)

/-- The finite set of actual weights supplies a nilpotence exponent. -/
theorem pow_weight_bound_eq_zero (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) :
    x ^ (2 * weightBound w + 1) = 0 := by
  let k := 2 * weightBound w + 1
  have hk : (k : ℤ) ≤ (k : ℤ) * a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ a by omega)
      (show (0 : ℤ) ≤ (k : ℤ) by omega)
  apply eq_zero_of_mem_above_bound w ((k : ℤ) * a) _ (x ^ k)
    (pow_mem_filtration w a x hx k)
  dsimp [k] at hk ⊢
  omega

theorem isNilpotent_of_positive_filtration (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) : IsNilpotent x :=
  ⟨2 * weightBound w + 1, pow_weight_bound_eq_zero w a ha x hx⟩

end Feit.WeightedMatrixFiltrationR2
