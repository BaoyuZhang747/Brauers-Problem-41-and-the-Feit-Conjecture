import Feit.RepresentationIdempotentCornerR2
import Mathlib.Algebra.Module.Submodule.Equiv

/-! The same range carrier in group-algebra and ordinary linear-map form.
The target is the existing subrepresentation of the original self-intertwiner.
No idempotence, finite dimension, or irreducibility of the ambient space is needed. -/

noncomputable section
namespace Feit.RepresentationRangeCarrierR14

open RepresentationIdempotentCornerR2

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (e : Representation.IntertwiningMap ρ ρ)

/-- Identify the group-algebra range with the literal range in the original space. -/
def literalRangeEquiv : Range ρ e ≃ₗ[K] LinearMap.range e.toLinearMap :=
  (LinearEquiv.ofInjective (rangeEmbedding ρ e) (rangeEmbedding_injective ρ e)).trans
    (LinearEquiv.ofEq _ _ (rangeEmbedding_range ρ e))

theorem literalRangeEquiv_apply (x : Range ρ e) :
    (literalRangeEquiv ρ e x : V) = rangeEmbedding ρ e x := rfl

theorem literalRangeEquiv_symm_apply (x : LinearMap.range e.toLinearMap) :
    rangeEmbedding ρ e ((literalRangeEquiv ρ e).symm x) = (x : V) := by
  calc
    rangeEmbedding ρ e ((literalRangeEquiv ρ e).symm x) =
        (literalRangeEquiv ρ e ((literalRangeEquiv ρ e).symm x) : V) := rfl
    _ = (x : V) := congrArg Subtype.val ((literalRangeEquiv ρ e).apply_symm_apply x)

/-- The existing range subrepresentation acts by the original group operators. -/
theorem literalRange_action (g : G) (x : LinearMap.range e.toLinearMap) :
    (e.range.toRepresentation g x : V) = ρ g (x : V) := rfl

/-- The carrier identification intertwines the same original group action. -/
def rangeRepresentationEquiv :
    Representation.Equiv (rangeRepresentation ρ e) e.range.toRepresentation :=
  Representation.Equiv.mk (literalRangeEquiv ρ e) (by
    intro g
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change rangeEmbedding ρ e (rangeRepresentation ρ e g x) =
      ρ g (rangeEmbedding ρ e x)
    exact rangeEmbedding_action ρ e g x)

theorem rangeRepresentationEquiv_apply (x : Range ρ e) :
    (rangeRepresentationEquiv ρ e x : V) = rangeEmbedding ρ e x := rfl

/-- Irreducibility of the selected range is preserved by this carrier identification. -/
theorem irreducible_iff :
    Representation.IsIrreducible (rangeRepresentation ρ e) ↔
      Representation.IsIrreducible e.range.toRepresentation := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  let f := Representation.IntertwiningMap.equivLinearMapAsModule
    (rangeRepresentation ρ e) e.range.toRepresentation
    (rangeRepresentationEquiv ρ e).toIntertwiningMap
  have hf : Function.Bijective f := (rangeRepresentationEquiv ρ e).bijective
  exact f.isSimpleModule_iff_of_bijective hf

end Feit.RepresentationRangeCarrierR14
