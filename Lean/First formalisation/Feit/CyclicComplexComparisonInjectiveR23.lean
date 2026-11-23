import Feit.CyclicComplexGeneratorPowerR23
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Injectivity of the SAME constituent-to-ambient comparison. The actual
range map is a submodule inclusion after the supplied equivalence; scalar
extension is injective because every vector space over a field is flat. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CyclicComplexComparisonInjectiveR23

variable {K V V₀ W W₀ : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module K V₀]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W₀] [Module ℂ W₀]

def rangeMap (S : Submodule K V₀) (t : V ≃ₗ[K] S) : V →ₗ[K] V₀ :=
  S.subtype.comp t.toLinearMap

theorem comparisonMap_injective (j : V →ₗ[K] V₀) (hj : Function.Injective j)
    (e : W ≃ₗ[ℂ] ℂ ⊗[K] V) (c : ℂ ⊗[K] V₀ ≃ₗ[ℂ] W₀) :
    Function.Injective (CyclicComplexGeneratorPowerR23.comparisonMap j e c) := by
  have hb : Function.Injective (j.baseChange ℂ) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap j hj
  exact c.injective.comp (hb.comp e.injective)

theorem range_comparisonMap_injective (S : Submodule K V₀) (t : V ≃ₗ[K] S)
    (e : W ≃ₗ[ℂ] ℂ ⊗[K] V) (c : ℂ ⊗[K] V₀ ≃ₗ[ℂ] W₀) :
    Function.Injective (CyclicComplexGeneratorPowerR23.comparisonMap
      (rangeMap S t) e c) := by
  apply comparisonMap_injective
  exact Subtype.val_injective.comp t.injective

end Feit.CyclicComplexComparisonInjectiveR23
