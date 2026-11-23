import Feit.HeckeLocalCornerCorrectionR18
import Feit.RepresentationNestedRangeR15

/-! The selected corner's literal nested range is the range of its
original operator. Both support equations and the comparison are derived
from the actual corner element. No global splitting or chosen constituent
equivalence is supplied. -/

noncomputable section
namespace Feit.HeckeCornerOriginalRangeR18
open Representation RepresentationIdempotentCornerR2
open HeckeLocalCornerCorrectionR18 RepresentationNestedRangeR15

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Semiring H] [Algebra K H] (rho : Representation K G V)
  (Phi : H ≃ₐ[K] IntertwiningMap rho rho) (e : H) (he : IsIdempotentElem e)

theorem image_support (p : he.Corner) :
    Phi e * Phi p.val = Phi p.val ∧ Phi p.val * Phi e = Phi p.val := by
  have hp := (Subsemigroup.mem_corner_iff he).mp p.property
  constructor
  · rw [← map_mul, hp.1]
  · rw [← map_mul, hp.2]

theorem exists_range_equiv (p : he.Corner) :
    ∃ q : Representation.Equiv
      (cornerAction rho Phi e he p).range.toRepresentation
      (Phi p.val).range.toRepresentation,
      ∀ x, (q x : V) =
        ((x.val : LinearMap.range (Phi e).toLinearMap) : V) := by
  let hE := mapped_idempotent Phi.toRingEquiv e he
  have hs := image_support rho Phi e he p
  have ht : localOperator rho (Phi e) (Phi p.val) hE hs.1 hs.2 =
      cornerAction rho Phi e he p := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (localOperator_apply rho (Phi e) (Phi p.val) hE hs.1 hs.2 x).trans
      (cornerAction_apply rho Phi e he p x).symm
  rw [← ht]
  exact ⟨rangeEquiv rho (Phi e) (Phi p.val) hE hs.1 hs.2,
    fun x => rangeEquiv_apply rho (Phi e) (Phi p.val) hE hs.1 hs.2 x⟩

end Feit.HeckeCornerOriginalRangeR18
