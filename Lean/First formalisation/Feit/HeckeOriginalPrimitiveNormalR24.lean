import Feit.HeckeOriginalPrimitiveMovingReturnR24
import Feit.OrdinaryRealization

/-! Irreducibility of the literal original primitive range is derived before
specializing the representation carrier. No extension, coefficient response,
primitive choice or global splitting is supplied. -/
noncomputable section
namespace Feit.HeckeOriginalPrimitiveNormalR24
open Representation PrimitiveIdempotentR2

variable {G V H : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V) (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e)

/-- The SAME primitive in the selected corner gives an irreducible original
normal-group subrepresentation, independently of the chosen cyclic extension. -/
theorem range_irreducible (pi : he.Corner) (hpi : IsPrimitive pi) :
    Representation.IsIrreducible (Phi pi.val).range.toRepresentation := by
  letI := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv
    (K := ℂ) (G := G)
    (V := (IntertwiningMap.range rho rho (Phi e)).toSubmodule)
    (A := he.Corner)
    (IntertwiningMap.range rho rho (Phi e)).toRepresentation
    (HeckeLocalCornerCorrectionR18.cornerAction rho Phi e he) pi hpi
  exact Feit.isIrreducible_of_representationEquiv
    (HeckeOriginalPrimitiveExtensionR18.rangeEquiv rho Phi e he pi).symm

end Feit.HeckeOriginalPrimitiveNormalR24
