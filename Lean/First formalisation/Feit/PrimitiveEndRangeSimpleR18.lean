import Feit.PrimitiveIdempotentR2
import Feit.IdempotentEndomorphismCornerR2
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Projection

/-! A primitive actual endomorphism of a semisimple module has simple range.
Primitivity excludes nontrivial range projections through the actual corner
equivalence. No matrix decomposition or scalar-corner hypothesis is used. -/

noncomputable section
namespace Feit.PrimitiveEndRangeSimpleR18
open PrimitiveIdempotentR2 IdempotentEndomorphismCornerR2

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (e : Module.End R M) (he : IsPrimitive e)

include he in
theorem range_nontrivial : Nontrivial (LinearMap.range e) :=
  (LinearMap.range e).nontrivial_iff_ne_bot.mpr
    (fun h => he.ne_zero (LinearMap.range_eq_bot.mp h))

include he in
theorem range_idempotent_zero_or_one (f : Module.End R (LinearMap.range e))
    (hf : IsIdempotentElem f) : f = 0 ∨ f = 1 := by
  let c := ringEquiv e he.idempotent
  have hp : IsIdempotentElem (c f).val := by
    have h := congrArg Subtype.val (hf.map c).eq
    exact h
  have hleft : e * (c f).val = (c f).val :=
    ((Subsemigroup.mem_corner_iff he.idempotent).mp (c f).property).1
  have hright : (c f).val * e = (c f).val :=
    ((Subsemigroup.mem_corner_iff he.idempotent).mp (c f).property).2
  by_cases hz : (c f).val = 0
  · left
    apply c.injective
    rw [map_zero]
    exact Subtype.ext hz
  · right
    have hpone := he.eq_of_subidempotent (c f).val hp hleft hright hz
    apply c.injective
    rw [map_one]
    exact Subtype.ext hpone.symm

variable [IsSemisimpleModule R M]

include he in
theorem range_simple : IsSimpleModule R (LinearMap.range e) := by
  letI : Nontrivial (LinearMap.range e) := range_nontrivial e he
  refine { eq_bot_or_eq_top := ?_ }
  intro S
  obtain ⟨T, hST⟩ := exists_isCompl S
  let p : Module.End R (LinearMap.range e) := S.projection T hST
  have hp : IsIdempotentElem p := Submodule.isIdempotentElem_projection hST
  have hr : LinearMap.range p = S := Submodule.range_projection hST
  rcases range_idempotent_zero_or_one e he p hp with hz | ho
  · left
    rw [hz, LinearMap.range_zero] at hr
    exact hr.symm
  · right
    have hpSurj : Function.Surjective p := by
      rw [ho]
      exact Function.surjective_id
    exact hr.symm.trans (LinearMap.range_eq_top.mpr hpSurj)

end Feit.PrimitiveEndRangeSimpleR18
