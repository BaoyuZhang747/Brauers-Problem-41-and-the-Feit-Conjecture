import Feit.RationalComponentInertiaR21

/-! A single-constructor proposition for the SAME chosen rational range.
Its only field is the existing range-equivalence proposition; the two
directions below explicitly identify the old and new hypotheses. -/

noncomputable section
open scoped TensorProduct
namespace Feit.RationalComponentInertiaWitnessR21
open Representation RationalHeckeCornerR2 StandardMatrixProductCornerR2
open MatrixComponentRangeR14

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]

/-- No constituent is chosen: this packages the supplied equivalence to the
range of the very same intertwiner. -/
inductive RangeWitness (ρ : Representation ℂ G V) (η : Irr G)
    (e : IntertwiningMap ρ ρ) : Prop where
  | intro (equivalent : RationalComponentInertiaR21.RangeEquivalent ρ η e) :
      RangeWitness ρ η e

variable (ρ : Representation ℂ G V) (η : Irr G)

theorem RangeWitness.equivalent (e : IntertwiningMap ρ ρ)
    (h : RangeWitness ρ η e) :
    RationalComponentInertiaR21.RangeEquivalent ρ η e := by
  cases h with
  | intro he => exact he

theorem rangeWitness_iff (e : IntertwiningMap ρ ρ) :
    RangeWitness ρ η e ↔ RationalComponentInertiaR21.RangeEquivalent ρ η e :=
  ⟨RangeWitness.equivalent ρ η e, RangeWitness.intro⟩

variable {A ι : Type*} [Semiring A] [Algebra ℚ A]
  [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (α : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap ρ ρ) (j₀ : ∀ i, n i)

/-- Open the one-field witness while the rational algebra is abstract, then
apply the already proved converse to the identical idempotent and range. -/
theorem unit_rational_component_commutes_iff
    (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0)
    (k : ι) (hη : RangeWitness ρ η (rationalImage n eA ρ α k (j₀ k)))
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * ρ g * T.inv = ρ (a g)) :
    Commute T.val (component n ρ (matrixDecomposition n eA ρ α) k 1).toLinearMap ↔
      ∀ g, η (a g) = η g := by
  have hη' := RangeWitness.equivalent ρ η _ hη
  exact RationalComponentInertiaR21.unit_rational_component_commutes_iff
    ρ η n eA α j₀ f hf k hη' a T hT

end Feit.RationalComponentInertiaWitnessR21
