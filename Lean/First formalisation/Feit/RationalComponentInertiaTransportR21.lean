import Feit.RationalComponentInertiaWitnessR21

/-! Transport inertia along a proved equality of the SAME chosen intertwiner.
The concrete caller supplies its actual image and value theorem; the range
witness is opened only after equality substitution over an abstract algebra. -/

noncomputable section
open scoped TensorProduct
namespace Feit.RationalComponentInertiaTransportR21
open Representation RationalHeckeCornerR2 StandardMatrixProductCornerR2
open MatrixComponentRangeR14 RationalComponentInertiaWitnessR21

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (η : Irr G)
  {A ι : Type*} [Semiring A] [Algebra ℚ A]
  [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (α : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap ρ ρ) (j₀ : ∀ i, n i)

/-- Preserve the given constituent and its exact range while substituting the
derived image equality, then invoke the existing rational-component criterion. -/
theorem unit_component_commutes_iff_of_image
    (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0)
    (k : ι) (e : IntertwiningMap ρ ρ)
    (he : e = rationalImage n eA ρ α k (j₀ k))
    (hη : RangeWitness ρ η e)
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * ρ g * T.inv = ρ (a g)) :
    Commute T.val (component n ρ (matrixDecomposition n eA ρ α) k 1).toLinearMap ↔
      ∀ g, η (a g) = η g := by
  subst e
  exact RationalComponentInertiaWitnessR21.unit_rational_component_commutes_iff
    ρ η n eA α j₀ f hf k hη a T hT

end Feit.RationalComponentInertiaTransportR21
