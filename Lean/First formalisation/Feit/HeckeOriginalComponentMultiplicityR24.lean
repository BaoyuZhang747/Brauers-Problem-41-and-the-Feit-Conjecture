import Feit.HeckeOriginalPrimitiveExtensionR18

/-! The SAME preselected primitive gives a nonzero original normal Hom map,
so its actual finite multiplicity is positive. The inclusion is constructed
through the existing value-preserving range comparison, without a new choice
of primitive, extension, multiplicity or nonzero Hom hypothesis. -/

noncomputable section
namespace Feit.HeckeOriginalComponentMultiplicityR24
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18

variable {K G V H : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Ring H] [Algebra K H] (rho : Representation K G V)
  (Phi : H ≃ₐ[K] IntertwiningMap rho rho) (e : H) (he : IsIdempotentElem e)
  (pi : he.Corner)

local notation "R" => localRepresentation rho Phi e
local notation "A" => cornerAction rho Phi e he
local notation "q" => HeckeOriginalPrimitiveExtensionR18.rangeEquiv rho Phi e he pi
local notation "M" => IntertwiningMap
  (Subrepresentation.toRepresentation (IntertwiningMap.range rho rho (Phi (Subtype.val pi)))) (R)

/-- The actual original primitive-range inclusion into the local component. -/
def inclusion : M :=
  let j : IntertwiningMap ((A) pi).range.toRepresentation (R) :=
    { toLinearMap := (LinearMap.range ((A) pi).toLinearMap).subtype
      isIntertwining' g := by ext x; rfl }
  j.comp (q).symm.toIntertwiningMap

theorem inclusion_apply (x : LinearMap.range (Phi pi.val).toLinearMap) :
    (inclusion rho Phi e he pi x : V) = (x : V) :=
  HeckeOriginalPrimitiveExtensionR18.rangeEquiv_symm_apply rho Phi e he pi x

theorem inclusion_ne_zero (hpi : IsPrimitive pi) : inclusion rho Phi e he pi ≠ 0 := by
  classical
  let p := (A) pi
  have hp : p ≠ 0 := by
    intro hz
    apply hpi.ne_zero
    apply (cornerAction rho Phi e he).injective
    exact hz.trans (cornerAction rho Phi e he).map_zero.symm
  have hn : ¬ ∀ x : LinearMap.range (Phi e).toLinearMap, p x = 0 := by
    intro hz
    apply hp
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact hz x
  obtain ⟨x, hx⟩ := not_forall.mp hn
  let y : LinearMap.range p.toLinearMap := ⟨p x, ⟨x, rfl⟩⟩
  intro hf
  have hz : inclusion rho Phi e he pi ((q) y) = 0 := by
    rw [hf]
    rfl
  change ((q).symm ((q) y)).val = 0 at hz
  have hy : ((q).symm ((q) y)).val = y.val :=
    congrArg (fun z : LinearMap.range p.toLinearMap => z.val) ((q).symm_apply_apply y)
  exact hx (hy.symm.trans hz)

theorem multiplicity_pos (hpi : IsPrimitive pi) : 0 < Module.finrank K (M) :=
  Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨inclusion rho Phi e he pi, inclusion_ne_zero rho Phi e he pi hpi⟩

end Feit.HeckeOriginalComponentMultiplicityR24
