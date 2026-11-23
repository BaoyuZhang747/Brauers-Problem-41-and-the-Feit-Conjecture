import Feit.MatrixComponentInertiaConverseR20
import Feit.RationalHeckeCornerR2

/-! Inertia for the same chosen rational-idempotent range, before any concrete
tensor algebra is substituted. The range predicate is named over an abstract
self-intertwiner, and the matrix-range comparison uses its proved equality. -/

noncomputable section
open scoped TensorProduct
namespace Feit.RationalComponentInertiaR21
open Representation RepresentationIdempotentCornerR2
open RationalHeckeCornerR2 StandardMatrixProductCornerR2 MatrixComponentRangeR14

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (η : Irr G)

/-- The given character is realized on this literal intertwiner range. -/
def RangeEquivalent (e : IntertwiningMap ρ ρ) : Prop :=
  Nonempty (Representation.Equiv η.realization.representation
    (rangeRepresentation ρ e))

variable {A ι : Type*} [Semiring A] [Algebra ℚ A]
  [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (α : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap ρ ρ) (j₀ : ∀ i, n i)

/-- Equality of the original idempotent images transports the same range
witness to the matrix-component criterion, with no new constituent choice. -/
theorem unit_rational_component_commutes_iff
    (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0)
    (k : ι) (hη : RangeEquivalent ρ η (rationalImage n eA ρ α k (j₀ k)))
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * ρ g * T.inv = ρ (a g)) :
    Commute T.val (component n ρ (matrixDecomposition n eA ρ α) k 1).toLinearMap ↔
      ∀ g, η (a g) = η g := by
  have hIdem := matrixIdempotent_eq_rationalImage n eA ρ α k (j₀ k)
  have hη' := Eq.mp (congrArg (RangeEquivalent ρ η) hIdem.symm) hη
  change Nonempty (Representation.Equiv η.realization.representation
    (rangeRepresentation ρ (MatrixProductRangeIrreducibilityR2.imageIdempotent
      n ρ (matrixDecomposition n eA ρ α) k (j₀ k)))) at hη'
  exact MatrixComponentInertiaConverseR20.unit_component_commutes_iff
    ρ η n (matrixDecomposition n eA ρ α) j₀ f hf k hη' a T hT

end Feit.RationalComponentInertiaR21
