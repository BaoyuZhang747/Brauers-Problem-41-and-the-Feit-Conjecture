import Feit.WeightedMatrixFiltrationR2
import Feit.NilpotentGeometricInverseR2
import Mathlib.Tactic.NoncommRing

/-! Actual subgroups of matrix units from the positive weight filtration.
Inverse closure is proved using a finite geometric polynomial, rather than
an ideal property in the full matrix algebra. -/

noncomputable section
namespace Feit.WeightedUnipotentSubgroupsR2

open WeightedMatrixFiltrationR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem pow_mem_same_filtration (w : n → ℤ) (a : ℤ) (ha : 0 ≤ a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) (k : ℕ) (hk : 0 < k) :
    x ^ k ∈ filtration K w a := by
  have hle : a ≤ (k : ℤ) * a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k by omega) ha
  exact filtration_antitone w hle (pow_mem_filtration w a x hx k)

theorem geometric_tail_mem (w : n → ℤ) (a : ℤ) (ha : 0 ≤ a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), x ^ j) - 1 ∈ filtration K w a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have heq : (∑ j ∈ Finset.range (k + 1), x ^ j) + x ^ (k + 1) - 1 =
          ((∑ j ∈ Finset.range (k + 1), x ^ j) - 1) + x ^ (k + 1) := by abel
      rw [heq]
      exact Submodule.add_mem _ ih (pow_mem_same_filtration w a ha x hx (k + 1) (by omega))

theorem inverse_one_add_sub_one_mem (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) :
    Ring.inverse (1 + x) - 1 ∈ filtration K w a := by
  have hneg : -x ∈ filtration K w a := Submodule.neg_mem _ hx
  have hpow := pow_weight_bound_eq_zero w a ha (-x) hneg
  have hsum := NilpotentGeometricInverseR2.inverse_one_sub_eq_sum (-x)
    (2 * weightBound w + 1) hpow
  rw [sub_neg_eq_add] at hsum
  rw [hsum]
  exact geometric_tail_mem w a ha.le (-x) hneg (2 * weightBound w)

theorem inverse_sub_one_mem (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : (Matrix n n K)ˣ) (hu : (u : Matrix n n K) - 1 ∈ filtration K w a) :
    (u⁻¹ : (Matrix n n K)ˣ).val - 1 ∈ filtration K w a := by
  have heq : 1 + ((u : Matrix n n K) - 1) = (u : Matrix n n K) := by abel
  have hmem := inverse_one_add_sub_one_mem w a ha ((u : Matrix n n K) - 1) hu
  rwa [heq, Ring.inverse_unit] at hmem

theorem mul_sub_one_identity (u v : (Matrix n n K)ˣ) :
    ((u * v : (Matrix n n K)ˣ) : Matrix n n K) - 1 =
      ((u : Matrix n n K) - 1) + ((v : Matrix n n K) - 1) +
        ((u : Matrix n n K) - 1) * ((v : Matrix n n K) - 1) := by
  simp only [Units.val_mul]
  noncomm_ring

variable (K)

/-- The actual subgroup of invertible matrices with positive weight support. -/
def unitSubgroup (w : n → ℤ) (a : ℤ) (ha : 0 < a) : Subgroup (Matrix n n K)ˣ where
  carrier := {u | (u : Matrix n n K) - 1 ∈ filtration K w a}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    change ((u * v : (Matrix n n K)ˣ) : Matrix n n K) - 1 ∈ filtration K w a
    rw [mul_sub_one_identity]
    apply Submodule.add_mem _ (Submodule.add_mem _ hu hv)
    exact filtration_antitone w (by omega : a ≤ a + a)
      (mul_mem_filtration w a a _ _ hu hv)
  inv_mem' := fun hu => inverse_sub_one_mem w a ha _ hu

@[simp] theorem mem_unitSubgroup (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : (Matrix n n K)ˣ) :
    u ∈ unitSubgroup K w a ha ↔ (u : Matrix n n K) - 1 ∈ filtration K w a := Iff.rfl

theorem unitSubgroup_antitone (w : n → ℤ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) : unitSubgroup K w b hb ≤ unitSubgroup K w a ha :=
  fun _ hu => filtration_antitone w hab hu

variable {K}

/-- Positive support itself constructs the invertible matrix `1+X`. -/
def oneAddUnit (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) : (Matrix n n K)ˣ :=
  (isNilpotent_of_positive_filtration w a ha x hx).isUnit_one_add.unit

@[simp] theorem oneAddUnit_val (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) :
    (oneAddUnit w a ha x hx : Matrix n n K) = 1 + x := IsUnit.unit_spec _

theorem oneAddUnit_mem (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) :
    oneAddUnit w a ha x hx ∈ unitSubgroup K w a ha := by
  rw [mem_unitSubgroup, oneAddUnit_val]
  simpa only [add_sub_cancel_left] using hx

variable (K)

/-- Exact coordinates for the actual subgroup. This is a set equivalence,
not a claim that multiplication is addition. -/
def oneAddEquiv (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    filtration K w a ≃ unitSubgroup K w a ha where
  toFun x := ⟨oneAddUnit w a ha x.val x.property, oneAddUnit_mem w a ha x.val x.property⟩
  invFun u := ⟨(u.val : Matrix n n K) - 1, u.property⟩
  left_inv x := by
    apply Subtype.ext
    simp only [oneAddUnit_val, add_sub_cancel_left]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    simp only [oneAddUnit_val]
    abel

end Feit.WeightedUnipotentSubgroupsR2
