import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Nilpotent.Basic
import Lean.Elab.Tactic.Omega

/-! Actual truncated Jordan shifts and the entry constraints on their
intertwiners. Coordinates run from zero to length minus one. The shift sends
the `j`-th vector to the `(j+1)`-st vector, or to zero at the end of the string.
All formulas are valid in arbitrary characteristic. -/

namespace Feit.JordanStringMatricesR2

variable (K : Type*) [Field K]

/-- Translation by `k` positions in the actual truncated string. -/
def translation (d k : ℕ) : Matrix (Fin d) (Fin d) K :=
  fun i j => if i.val = j.val + k then 1 else 0

/-- The literal nilpotent Jordan shift. -/
def shift (d : ℕ) : Matrix (Fin d) (Fin d) K := translation K d 1

variable {K}

theorem translation_mul_apply_of_le {d e : ℕ} (k : ℕ)
    (x : Matrix (Fin d) (Fin e) K) (i : Fin d) (j : Fin e) (hki : k ≤ i.val) :
    (translation K d k * x) i j = x ⟨i.val - k, by omega⟩ j := by
  let a : Fin d := ⟨i.val - k, by omega⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single a]
  · simp [translation, a, Nat.sub_add_cancel hki]
  · intro b hba
    have hb : i.val ≠ b.val + k := by
      intro hb
      apply hba
      apply Fin.ext
      dsimp [a]
      omega
    simp [translation, hb]

theorem translation_mul_apply_of_lt {d e : ℕ} (k : ℕ)
    (x : Matrix (Fin d) (Fin e) K) (i : Fin d) (j : Fin e) (hik : i.val < k) :
    (translation K d k * x) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  have ha : i.val ≠ a.val + k := by omega
  simp [translation, ha]

theorem mul_translation_apply_of_lt {d e : ℕ} (k : ℕ)
    (x : Matrix (Fin d) (Fin e) K) (i : Fin d) (j : Fin e) (hjk : j.val + k < e) :
    (x * translation K e k) i j = x i ⟨j.val + k, hjk⟩ := by
  let a : Fin e := ⟨j.val + k, hjk⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single a]
  · simp [translation, a]
  · intro b hba
    have hb : b.val ≠ j.val + k := by
      intro hb
      exact hba (Fin.ext hb)
    simp [translation, hb]

theorem mul_translation_apply_of_le {d e : ℕ} (k : ℕ)
    (x : Matrix (Fin d) (Fin e) K) (i : Fin d) (j : Fin e) (hjk : e ≤ j.val + k) :
    (x * translation K e k) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  have ha : a.val ≠ j.val + k := by omega
  simp [translation, ha]

variable (K)

@[simp] theorem translation_zero (d : ℕ) : translation K d 0 = 1 := by
  ext i j
  simp only [translation, Nat.add_zero, Matrix.one_apply]
  congr 1
  exact propext Fin.ext_iff.symm

theorem translation_add (d k l : ℕ) :
    translation K d (k + l) = translation K d k * translation K d l := by
  ext i j
  by_cases hki : k ≤ i.val
  · rw [translation_mul_apply_of_le k _ i j hki]
    dsimp [translation]
    congr 1
    apply propext
    omega
  · rw [translation_mul_apply_of_lt k _ i j (by omega)]
    have hij : i.val ≠ j.val + (k + l) := by omega
    simp [translation, hij]

theorem shift_pow (d k : ℕ) : shift K d ^ k = translation K d k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, shift, ← translation_add]

theorem translation_eq_zero (d k : ℕ) (hdk : d ≤ k) : translation K d k = 0 := by
  ext i j
  have hij : i.val ≠ j.val + k := by omega
  simp [translation, hij]

theorem shift_pow_length (d : ℕ) : shift K d ^ d = 0 := by
  rw [shift_pow, translation_eq_zero K d d le_rfl]

theorem shift_nilpotent (d : ℕ) : IsNilpotent (shift K d) := ⟨d, shift_pow_length K d⟩

variable {K}

theorem translation_intertwines {d e : ℕ} (x : Matrix (Fin d) (Fin e) K)
    (hx : shift K d * x = x * shift K e) (k : ℕ) :
    translation K d k * x = x * translation K e k := by
  rw [← shift_pow, ← shift_pow]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hx,
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- Intertwining forces every nonzero entry to lie on or below the diagonal. -/
theorem column_le_row_of_entry_ne_zero {d e : ℕ} (x : Matrix (Fin d) (Fin e) K)
    (hx : shift K d * x = x * shift K e) (i : Fin d) (j : Fin e)
    (hij : x i j ≠ 0) : j.val ≤ i.val := by
  by_contra h
  let z : Fin e := ⟨0, by omega⟩
  have heq := congrArg (fun a : Matrix (Fin d) (Fin e) K => a i z)
    (translation_intertwines x hx j.val)
  rw [translation_mul_apply_of_lt j.val x i z (by omega),
    mul_translation_apply_of_lt j.val x i z (by dsimp [z]; omega)] at heq
  apply hij
  simpa [z] using heq.symm

/-- The far endpoint of the source string imposes the other boundary
condition on a nonzero matrix entry. -/
theorem length_le_offset_of_entry_ne_zero {d e : ℕ} (x : Matrix (Fin d) (Fin e) K)
    (hx : shift K d * x = x * shift K e) (i : Fin d) (j : Fin e)
    (hij : x i j ≠ 0) : d ≤ e + (i.val - j.val) := by
  have hji := column_le_row_of_entry_ne_zero x hx i j hij
  by_contra h
  let a : Fin d := ⟨i.val + (e - j.val), by omega⟩
  have heq := congrArg (fun b : Matrix (Fin d) (Fin e) K => b a j)
    (translation_intertwines x hx (e - j.val))
  rw [translation_mul_apply_of_le (e - j.val) x a j (by dsimp [a]; omega),
    mul_translation_apply_of_le (e - j.val) x a j (by omega)] at heq
  have ha : (⟨a.val - (e - j.val), by omega⟩ : Fin d) = i := by
    apply Fin.ext
    dsimp [a]
    omega
  rw [ha] at heq
  exact hij heq

end Feit.JordanStringMatricesR2
