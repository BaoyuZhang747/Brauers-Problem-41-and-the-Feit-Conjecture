import Feit.LinearRangeRepresentationTransportR23

/-! An actual ambient intertwining law identifies the restriction of the
same conjugated representation with the given subrepresentation. -/
noncomputable section
namespace Feit.LinearRangeRestrictionTransportR23

variable {K G L V U : Type*} [Field K] [Monoid G] [Monoid L]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

theorem transport_restrict (rho : Representation K G U)
    (S : Subrepresentation rho) (q : V →ₗ[K] U) (hq : Function.Injective q)
    (hS : LinearMap.range q = S.toSubmodule)
    (R : Representation K L V) (inclusion : G →* L)
    (hnormal : ∀ g x, q (R (inclusion g) x) = rho g (q x)) (g : G) :
    LinearRangeRepresentationTransportR23.transport q hq S.toSubmodule hS R
      (inclusion g) = S.toRepresentation g := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change q (R (inclusion g)
    ((LinearRangeRepresentationTransportR23.rangeEquiv q hq S.toSubmodule hS).symm x)) =
      rho g x.val
  rw [hnormal]
  exact congrArg (rho g) (congrArg Subtype.val
    ((LinearRangeRepresentationTransportR23.rangeEquiv q hq S.toSubmodule hS).apply_symm_apply x))

end Feit.LinearRangeRestrictionTransportR23
