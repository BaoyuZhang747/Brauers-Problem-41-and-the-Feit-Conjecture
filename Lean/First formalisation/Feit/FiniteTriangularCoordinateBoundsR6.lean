import Feit.FiniteShapeDominanceR3
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.WellFounded

/-! Finite triangular inversion for literal partition dominance. Evaluation
functionals and a basis with triangular values imply bounds on its actual
coordinates. No desired coordinate or polynomial result is a premise. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteTriangularCoordinateBoundsR6
open FiniteHomogeneousSymmetricR3 FiniteShapeDominanceR3
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {n d : ℕ}

theorem reverseStrictDominance_wellFounded :
    WellFounded (fun i j : Shapes n d => StrictDominance j i) := by
  let : IsTrans (Shapes n d) (fun i j => StrictDominance j i) :=
    ⟨fun _ _ _ h₁ h₂ => strictDominance_trans h₂ h₁⟩
  let : Std.Irrefl (fun i j : Shapes n d => StrictDominance j i) :=
    ⟨strictDominance_irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

variable (b : Module.Basis (Shapes n d) R M)
  (t : Shapes n d → M →ₗ[R] R)
  (hdiag : ∀ i, t i (b i) = 1)
  (htri : ∀ i j, ¬ Dominates i j → t j (b i) = 0)

theorem evaluation_expansion (f : M) (j : Shapes n d) :
    ∑ i : Shapes n d, b.repr f i * t j (b i) = t j f := by
  have he := congrArg (t j) (b.sum_repr f)
  simpa only [map_sum, map_smul, smul_eq_mul] using he

include hdiag htri

theorem coordinate_eq_zero (f : M) (a : Shapes n d)
    (hf : ∀ j, ¬ Dominates a j → t j f = 0) :
    ∀ j, ¬ Dominates a j → b.repr f j = 0 := by
  intro j
  induction j using reverseStrictDominance_wellFounded.induction with
  | h j ih =>
    intro haj
    have he := evaluation_expansion b t f j
    rw [Finset.sum_eq_single j] at he
    · simpa only [hdiag, mul_one, hf j haj] using he
    · intro i _ hij
      by_cases hd : Dominates i j
      · have hai : ¬ Dominates a i := fun h => haj (dominates_trans h hd)
        rw [ih i ⟨hd, Ne.symm hij⟩ hai, zero_mul]
      · rw [htri i j hd, mul_zero]
    · simp

theorem coordinate_top (f : M) (a : Shapes n d)
    (hf : ∀ j, ¬ Dominates a j → t j f = 0) :
    b.repr f a = t a f := by
  have he := evaluation_expansion b t f a
  rw [Finset.sum_eq_single a] at he
  · simpa only [hdiag, mul_one] using he
  · intro i _ hia
    by_cases hd : Dominates i a
    · have hai : ¬ Dominates a i := fun h => hia (dominates_antisymm hd h)
      rw [coordinate_eq_zero b t hdiag htri f a hf i hai, zero_mul]
    · rw [htri i a hd, mul_zero]
  · simp

end Feit.FiniteTriangularCoordinateBoundsR6
