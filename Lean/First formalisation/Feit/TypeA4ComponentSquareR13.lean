import Feit.TypeA4LongestWordUnitR13
import Mathlib.Data.Matrix.Basis

/-! The square of the actual ten-letter type-A4 word is a nonzero scalar
in each surjective full-matrix component. Centrality and invertibility are
derived from that word, rather than supplied as component assumptions.
This does not yet assert positivity or rational square normalization. -/
noncomputable section
namespace Feit.TypeA4ComponentSquareR13
open CoxeterHeckePresentationR2 TypeA4LongestWordR13 TypeA4LongestWordUnitR13

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem exists_square_scalar (q : K)
    (rho : TypeA K 5 q →ₐ[K] Matrix I I K) (hrho : Function.Surjective rho) :
    ∃ c : K, Matrix.scalar I c = rho (delta q) ^ 2 := by
  apply Matrix.mem_range_scalar_of_commute_single
  intro i j _
  obtain ⟨x, hx⟩ := hrho (Matrix.single i j 1)
  change Matrix.single i j 1 * rho (delta q) ^ 2 =
    rho (delta q) ^ 2 * Matrix.single i j 1
  rw [← hx, ← map_pow, ← map_mul, ← map_mul]
  exact congrArg rho (delta_sq_central q x).symm

theorem square_scalar_ne_zero [Nonempty I] (q : K) (hq : q ≠ 0)
    (rho : TypeA K 5 q →ₐ[K] Matrix I I K) (c : K)
    (hc : Matrix.scalar I c = rho (delta q) ^ 2) : c ≠ 0 := by
  have hu : IsUnit (rho (delta q)) := by
    simpa only [deltaUnit_val] using
      (deltaUnit q hq).isUnit.map rho
  intro hzero
  have hz : rho (delta q) ^ 2 = 0 := by simpa [hzero] using hc.symm
  exact (hu.pow 2).ne_zero hz

theorem exists_nonzero_square_scalar [Nonempty I] (q : K) (hq : q ≠ 0)
    (rho : TypeA K 5 q →ₐ[K] Matrix I I K) (hrho : Function.Surjective rho) :
    ∃ c : K, c ≠ 0 ∧ Matrix.scalar I c = rho (delta q) ^ 2 := by
  obtain ⟨c, hc⟩ := exists_square_scalar q rho hrho
  exact ⟨c, square_scalar_ne_zero q hq rho c hc, hc⟩

theorem mapped_delta_fixed (q : K)
    (rho : TypeA K 5 q →ₐ[K] Matrix I I K)
    (sigma : Matrix I I K →ₐ[K] Matrix I I K)
    (h : ∀ i, sigma (rho (simple q i)) = rho (simple q i)) :
    sigma (rho (delta q)) = rho (delta q) := by
  simp only [delta, longestWord, word_cons, word_nil, map_mul, map_one, h]

theorem scaled_delta_fixed (q s : K)
    (rho : TypeA K 5 q →ₐ[K] Matrix I I K)
    (sigma : Matrix I I K →ₐ[K] Matrix I I K)
    (h : ∀ i, sigma (rho (simple q i)) = rho (simple q i)) :
    sigma (s • rho (delta q)) = s • rho (delta q) := by
  rw [map_smul, mapped_delta_fixed q rho sigma h]

end Feit.TypeA4ComponentSquareR13
