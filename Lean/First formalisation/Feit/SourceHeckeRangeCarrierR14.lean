import Feit.SourceHeckeCornerR2
import Feit.RepresentationRangeCarrierR14
import Feit.ScalarEndomorphismAbsoluteIrreducibilityR2

/-! The actual primitive rational Hecke range, on the same literal carrier
used by semilinear restriction. Irreducibility comes from the genuine split
corner, and finite dimension comes from the finite original group. -/

noncomputable section
namespace Feit.SourceHeckeRangeCarrierR14

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

include n eA in
theorem primitive_range_irreducible (e : A) (he : IsPrimitive e) :
    Representation.IsIrreducible (SourceHeckeCornerR2.image ρ α e).range.toRepresentation :=
  (RepresentationRangeCarrierR14.irreducible_iff ρ (SourceHeckeCornerR2.image ρ α e)).mp
    (SourceHeckeCornerR2.primitive_range_irreducible n eA ρ α e he)

include n eA in
theorem primitive_range_finiteDimensional (e : A) (he : IsPrimitive e) :
    FiniteDimensional K (LinearMap.range (SourceHeckeCornerR2.image ρ α e).toLinearMap) := by
  exact @ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible
    K G (LinearMap.range (SourceHeckeCornerR2.image ρ α e).toLinearMap) _ _ _ _ _
    (SourceHeckeCornerR2.image ρ α e).range.toRepresentation
    (primitive_range_irreducible n eA ρ α e he)

end Feit.SourceHeckeRangeCarrierR14
