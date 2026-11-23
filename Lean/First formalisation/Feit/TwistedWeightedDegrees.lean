import Feit.TwistedDegreeParity

/-!
# Odd weighted sums of actual simple twisted-module degrees

Source: `parts/abelian_two_detector.tex`, lines 103–107. The parity argument
uses the dimensions of actual simple modules. Construction of the modular
constituents, their multiplicities, and the equality with a reduction
coefficient are not asserted here.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open scoped BigOperators
open ProjectiveCochains ProjectiveObstruction

variable {P K ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
variable [Field K] [IsAlgClosed K] [Fintype ι]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
variable (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
variable [∀ i, Module (algebra f hf hn) (M i)]
variable [∀ i, IsScalarTower K (algebra f hf hn) (M i)]
variable [∀ i, IsSimpleModule (algebra f hf hn) (M i)]

include hf hn in
theorem isCoboundary_of_odd_weighted_simple_degrees
    (hP : IsPGroup 2 P) (hchar : ringChar K ≠ 2) (w : ι → ℕ)
    (hodd : Odd (∑ i, w i * Module.finrank K (M i))) : IsCoboundary f := by
  by_contra hobs
  have he : ∀ i, Even (Module.finrank K (M i)) := fun i =>
    simple_finrank_even_of_not_coboundary f hf hn (M i) hP hchar hobs
  choose k hk using he
  apply (Nat.not_even_iff_odd.mpr hodd)
  refine ⟨∑ i, w i * k i, ?_⟩
  simp only [hk, mul_add, Finset.sum_add_distrib]

end Feit.TwistedGroupAlgebra
