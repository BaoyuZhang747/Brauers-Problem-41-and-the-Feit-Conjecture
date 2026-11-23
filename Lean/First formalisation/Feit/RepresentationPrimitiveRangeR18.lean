import Feit.PrimitiveEndRangeSimpleR18
import Feit.RepresentationLiteralRangeCornerR14
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Irreducible

/-! The literal range of an actual primitive Hecke idempotent is irreducible.
The full intertwiner algebra equivalence transports primitivity to the actual
group-algebra endomorphism ring, and Maschke supplies semisimplicity. -/

noncomputable section
namespace Feit.RepresentationPrimitiveRangeR18
open Representation PrimitiveIdempotentR2 RepresentationIdempotentCornerR2

variable {K G V A : Type*} [Field K] [Group G] [Finite G]
  [NeZero (Nat.card G : K)] [AddCommGroup V] [Module K V]
  [Ring A] [Algebra K A] (rho : Representation K G V)
  (Phi : A ≃ₐ[K] IntertwiningMap rho rho) (e : A) (he : IsPrimitive e)

include he in
theorem range_irreducible :
    Representation.IsIrreducible (Phi e).range.toRepresentation := by
  let E : A ≃+* Module.End (MonoidAlgebra K G) rho.asModule :=
    Phi.toRingEquiv.trans (IntertwiningMap.equivAlgEnd rho).toRingEquiv
  have hE : IsPrimitive (E e) := he.mapRingEquiv E
  letI : IsSimpleModule (MonoidAlgebra K G) (Range rho (Phi e)) :=
    PrimitiveEndRangeSimpleR18.range_simple (E e) hE
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact IsSimpleModule.congr
    (RepresentationLiteralRangeCornerR14.moduleRangeEquiv rho (Phi e))

end Feit.RepresentationPrimitiveRangeR18
