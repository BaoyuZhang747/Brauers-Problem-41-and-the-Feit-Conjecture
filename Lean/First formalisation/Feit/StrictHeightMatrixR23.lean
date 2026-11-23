import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.CharP.Lemmas

/-! Strict increase of an integer height forces a matrix to be nilpotent.
In prime characteristic this gives a prime-power period for a unit whose
difference from the identity has the same strict support. No ordering of
the index type, triangularization, or nilpotence premise is supplied. -/
namespace Feit.StrictHeightMatrixR23

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

theorem pow_apply_eq_zero_of_height (h : I → ℤ) (M : Matrix I I R)
    (hM : ∀ a b, h a ≤ h b → M a b = 0) (n : ℕ) :
    ∀ a b, h a < h b + (n : ℤ) → (M ^ n) a b = 0 := by
  induction n with
  | zero =>
      intro a b hab
      rw [pow_zero]
      apply Matrix.one_apply_ne
      intro he
      subst b
      omega
  | succ n ih =>
      intro a b hab
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro c _
      by_cases hac : h a < h c + (n : ℤ)
      · rw [ih a c hac, zero_mul]
      · rw [hM c b (by omega), mul_zero]

theorem pow_eq_zero_of_height_bounds (h : I → ℤ) (M : Matrix I I R)
    (hM : ∀ a b, h a ≤ h b → M a b = 0)
    (lo hi : ℤ) (hlo : ∀ a, lo ≤ h a) (hhi : ∀ a, h a ≤ hi) :
    M ^ ((hi - lo).toNat + 1) = 0 := by
  ext a b
  apply pow_apply_eq_zero_of_height h M hM
  have ha := hhi a
  have hb := hlo b
  omega

theorem isNilpotent_of_height [Nonempty I] (h : I → ℤ) (M : Matrix I I R)
    (hM : ∀ a b, h a ≤ h b → M a b = 0) : IsNilpotent M := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  exact ⟨(h b - h a).toNat + 1,
    pow_eq_zero_of_height_bounds h M hM (h a) (h b)
      (fun c => ha c (Finset.mem_univ c)) (fun c => hb c (Finset.mem_univ c))⟩

theorem exists_unit_prime_power_eq_one [Nonempty I] (p : ℕ)
    [Fact p.Prime] [CharP R p] (h : I → ℤ) (u : (Matrix I I R)ˣ)
    (hu : ∀ a b, h a ≤ h b → (u.val - 1) a b = 0) :
    ∃ n : ℕ, u ^ (p ^ n) = 1 := by
  obtain ⟨n, hn⟩ := isNilpotent_of_height h (u.val - 1) hu
  have hnle : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hz : (u.val - 1) ^ (p ^ n) = 0 := pow_eq_zero_of_le hnle hn
  have hpzero : (p : Matrix I I R) = 0 := by
    ext a b
    simp [Matrix.natCast_apply, CharP.cast_eq_zero R p]
  refine ⟨n, ?_⟩
  apply Units.ext
  change u.val ^ (p ^ n) = 1
  have he := (Commute.one_right (u.val - 1)).add_pow_prime_pow_eq'
    (Fact.out : p.Prime) n
  simpa [hz, hpzero] using he

end Feit.StrictHeightMatrixR23
