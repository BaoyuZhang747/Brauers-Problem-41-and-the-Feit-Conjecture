import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Cast.Field

/-! Clear the actual denominators of a finite norm identity before reduction.
Only the first factor must have zero residue. No conjugation or stability of
the chosen prime is required. -/

open scoped BigOperators

namespace Feit.ResidueNormDenominatorsR12

variable {O C K Q : Type*} [CommRing O] [Field C] [CharZero C]
  [Field K] [Fintype Q]

theorem exists_denominator_dvd (j : O →+* C) (hj : Function.Injective j)
    (f : O →+* K) (ell : ℕ) [CharP K ell]
    (a b : Q → O) (d : Q → ℕ) (hd : ∀ i, 0 < d i)
    (hnorm : ∑ i, j (a i) * j (b i) / (d i : C) = 1)
    (hzero : ∀ i, f (a i) = 0) : ∃ i, ell ∣ d i := by
  classical
  have hcleared :
      ∑ i, (a i * b i) * ∏ t ∈ Finset.univ.erase i, (d t : O) =
        ∏ i, (d i : O) := by
    apply hj
    simp only [map_sum, map_mul, map_prod, map_natCast]
    calc
      ∑ i, (j (a i) * j (b i)) * ∏ t ∈ Finset.univ.erase i, (d t : C) =
          (∑ i, j (a i) * j (b i) / (d i : C)) * ∏ i, (d i : C) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_prod_erase Finset.univ (fun t => (d t : C)) hi]
        rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hd i).ne')]
      _ = ∏ i, (d i : C) := by rw [hnorm, one_mul]
  have hz : (∏ i, (d i : K)) = 0 := by
    have h := congrArg f hcleared
    simpa only [map_sum, map_mul, map_prod, map_natCast, hzero,
      zero_mul, Finset.sum_const_zero] using h.symm
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨i, (CharP.cast_eq_zero_iff K ell (d i)).mp hi⟩

end Feit.ResidueNormDenominatorsR12
