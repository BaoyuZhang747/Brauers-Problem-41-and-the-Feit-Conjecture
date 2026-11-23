import Feit.WeightedRegularSemisimplicityR2
import Feit.ScalarExtensionSemisimplicityR2
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Positive weighted regular representations of genuine rational algebras.
The real algebra is literally `ℝ ⊗[ℚ] A`; its basis, multiplication entries
and generating family are obtained by scalar extension. No presentation
base-change identification or faithful star-image is an input.
-/

noncomputable section
open scoped TensorProduct
namespace Feit.RationalWeightedRegularR2

variable {A W ι : Type*} [Ring A] [Algebra ℚ A] [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem baseChange_coefficient (b : Module.Basis W ℚ A) (x : A) (u v : W) :
    (b.baseChange ℝ).repr ((1 ⊗ₜ[ℚ] x) * (b.baseChange ℝ v)) u =
      (b.repr (x * b v) u : ℝ) := by
  simp [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Module.Basis.baseChange_repr_tmul]

omit [Fintype W] [DecidableEq W] in
theorem baseChange_generators (g : ι → A)
    (hgen : Algebra.adjoin ℚ (Set.range g) = ⊤) :
    Algebra.adjoin ℝ (Set.range (fun i => (1 : ℝ) ⊗ₜ[ℚ] g i)) = ⊤ := by
  simpa only [← Set.range_comp, Function.comp_def] using
    (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (R := ℚ) (A := ℝ)
      (Set.range g) hgen)

theorem scalarExtension_isSemisimple (b : Module.Basis W ℚ A)
    (weight : W → ℚ) (hpos : ∀ w, 0 < weight w) (g : ι → A)
    (hgen : Algebra.adjoin ℚ (Set.range g) = ⊤)
    (hbalance : ∀ i u v, weight u * b.repr (g i * b v) u =
      weight v * b.repr (g i * b u) v) : IsSemisimpleRing (ℝ ⊗[ℚ] A) := by
  apply WeightedRegularSemisimplicityR2.isSemisimple_of_weighted_generators
    (b.baseChange ℝ) (fun w => (weight w : ℝ))
    (fun w => by exact_mod_cast hpos w) (fun i => (1 : ℝ) ⊗ₜ[ℚ] g i)
    (baseChange_generators g hgen)
  intro i u v
  rw [baseChange_coefficient, baseChange_coefficient]
  exact_mod_cast hbalance i u v

theorem isSemisimple_of_weighted_generators (b : Module.Basis W ℚ A)
    (weight : W → ℚ) (hpos : ∀ w, 0 < weight w) (g : ι → A)
    (hgen : Algebra.adjoin ℚ (Set.range g) = ⊤)
    (hbalance : ∀ i u v, weight u * b.repr (g i * b v) u =
      weight v * b.repr (g i * b u) v) : IsSemisimpleRing A := by
  let : Module.Finite ℚ A := Module.Finite.of_basis b
  let : IsSemisimpleRing (ℝ ⊗[ℚ] A) := scalarExtension_isSemisimple b weight hpos g hgen hbalance
  exact ScalarExtensionSemisimplicityR2.isSemisimple_of_scalar_extension ℚ ℝ A

end Feit.RationalWeightedRegularR2
