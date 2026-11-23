import Feit.RationalWeightedRegularR2

/-! The explicit rational-to-real adjoint step for an abstract basis.
All regular-action arguments are supplied before any chosen Coxeter basis
is substituted, keeping the actual weighted coefficient law visible. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalWeightedAdjointR13
open WeightedRegularSemisimplicityR2

theorem selfAdjoint {A W : Type*} [Ring A] [Algebra ℚ A]
    [Fintype W] [DecidableEq W] (b : Module.Basis W ℚ A)
    (weight : W → ℚ) (hpos : ∀ w, 0 < weight w) (x : A)
    (hbalance : ∀ u v, weight u * b.repr (x * b v) u =
      weight v * b.repr (x * b u) v) :
    star (regularMatrix (b.baseChange ℝ) (fun w => (weight w : ℝ))
      (fun w => by exact_mod_cast hpos w) ((1 : ℝ) ⊗ₜ[ℚ] x)) =
      regularMatrix (b.baseChange ℝ) (fun w => (weight w : ℝ))
        (fun w => by exact_mod_cast hpos w) ((1 : ℝ) ⊗ₜ[ℚ] x) := by
  exact regularMatrix_selfAdjoint (b.baseChange ℝ) (fun w => (weight w : ℝ))
    (fun w => by exact_mod_cast hpos w) ((1 : ℝ) ⊗ₜ[ℚ] x) (fun u v => by
      rw [RationalWeightedRegularR2.baseChange_coefficient,
        RationalWeightedRegularR2.baseChange_coefficient]
      exact_mod_cast hbalance u v)

end Feit.RationalWeightedAdjointR13
