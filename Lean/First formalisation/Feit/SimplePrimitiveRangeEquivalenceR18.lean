import Feit.SimpleRingCrossCornerR18
import Feit.PrimitiveEndRangeSimpleR18
import Feit.RepresentationLiteralRangeCornerR14
import Feit.RationalPrimitiveRangeEquivalenceR14
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Irreducible

/-! Primitive ranges in one actual simple local commutant are equivalent.
The comparison has the literal value f*u on the original vector carrier.
Only a ring equivalence with the full local commutant is used; no scalar
algebra structure, matrix splitting or coefficient fixedness is assumed. -/

noncomputable section
namespace Feit.SimplePrimitiveRangeEquivalenceR18
open Representation PrimitiveIdempotentR2 RepresentationIdempotentCornerR2

variable {K G V A : Type*} [Field K] [Group G] [Finite G]
  [NeZero (Nat.card G : K)] [AddCommGroup V] [Module K V] [Ring A]
  (rho : Representation K G V) (Phi : A ≃+* IntertwiningMap rho rho)

theorem range_irreducible_of_ringEquiv (e : A) (he : IsPrimitive e) :
    Representation.IsIrreducible (Phi e).range.toRepresentation := by
  let E : A ≃+* Module.End (MonoidAlgebra K G) rho.asModule :=
    Phi.trans (IntertwiningMap.equivAlgEnd rho).toRingEquiv
  have hE : IsPrimitive (E e) := he.mapRingEquiv E
  letI : IsSimpleModule (MonoidAlgebra K G) (Range rho (Phi e)) :=
    PrimitiveEndRangeSimpleR18.range_simple (E e) hE
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact IsSimpleModule.congr
    (RepresentationLiteralRangeCornerR14.moduleRangeEquiv rho (Phi e))

variable [IsSimpleRing A]

theorem exists_range_equiv (e f : A) (he : IsPrimitive e) (hf : IsPrimitive f) :
    ∃ u : A, f * u * e ≠ 0 ∧
      ∃ t : Representation.Equiv (Phi e).range.toRepresentation
        (Phi f).range.toRepresentation,
        ∀ x, (t x : V) = Phi f (Phi u (x : V)) := by
  obtain ⟨u, hu⟩ := SimpleRingCrossCornerR18.exists_cross_corner e f he.ne_zero hf.ne_zero
  letI := range_irreducible_of_ringEquiv rho Phi e he
  letI := range_irreducible_of_ringEquiv rho Phi f hf
  have hprod : Phi f * Phi u * Phi e ≠ 0 := by
    intro hz
    apply hu
    apply Phi.injective
    simpa only [map_mul, map_zero] using hz
  let t := RationalPrimitiveRangeEquivalenceR14.rangeMap rho (Phi e) (Phi f) (Phi u)
  have ht : t ≠ 0 :=
    RationalPrimitiveRangeEquivalenceR14.rangeMap_ne_zero rho _ _ _ hprod
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero t).resolve_right ht
  exact ⟨u, hu, t.ofBijective hb, fun _ => rfl⟩

end Feit.SimplePrimitiveRangeEquivalenceR18
