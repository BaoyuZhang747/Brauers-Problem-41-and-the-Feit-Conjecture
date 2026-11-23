import Feit.IdempotentEndomorphismCornerR2

/-! Scalar compatibility of the concrete range/corner equivalence. In
particular, the statement that every corner element is a scalar multiple
of e is exactly the statement that every range endomorphism is scalar.
This is a proved equivalence, not an asserted scalar-corner hypothesis. -/

noncomputable section
namespace Feit.IdempotentCornerScalarsR2
open IdempotentEndomorphismCornerR2

variable {K R M : Type*} [CommRing K] [Ring R] [Algebra K R]
  [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
  (e : Module.End R M) (he : IsIdempotentElem e)

theorem extend_smul (a : K) (f : Module.End R (LinearMap.range e)) :
    extend e (a • f) = a • extend e f := by
  ext x
  rfl

theorem scalar_corner_iff :
    (∀ c : he.Corner, ∃ a : K, c.val = a • e) ↔
      ∀ f : Module.End R (LinearMap.range e), ∃ a : K, f = a • 1 := by
  constructor
  · intro h f
    obtain ⟨a, ha⟩ := h (ringEquiv e he f)
    refine ⟨a, ?_⟩
    apply (ringEquiv e he).injective
    apply Subtype.ext
    change extend e f = extend e (a • 1)
    rw [extend_smul, extend_one]
    exact ha
  · intro h c
    obtain ⟨a, ha⟩ := h ((ringEquiv e he).symm c)
    refine ⟨a, ?_⟩
    have heq := congrArg (fun f => (ringEquiv e he f).val) ha
    rw [RingEquiv.apply_symm_apply] at heq
    change c.val = extend e (a • 1) at heq
    simpa only [extend_smul, extend_one] using heq

end Feit.IdempotentCornerScalarsR2
