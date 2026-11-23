import Feit.CoinductionSupport

/-!
# Uniqueness of actual inertia extensions under coinduction

An equivalence of coinduced modules gives a supported subgroup intertwiner.
Outside the inertia subgroup its normal evaluations vanish by simplicity;
evaluation at one is therefore nonzero and recovers the inducing equivalence.
The separation hypothesis names actual normal-module equivalences, not traces.
-/

noncomputable section
namespace Feit.CoinductionExtensionUniqueness

open Representation CoinductionSupport

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (H N : Subgroup G) [N.Normal] (hNH : N ≤ H)
  (X : Representation K H V) (Y : Representation K H W)

/-- Restrict an ambient coinduction equivalence to the actual supported vectors. -/
def supportedTransport
    (F : Equiv (coind H.subtype X) (coind H.subtype Y)) :
    IntertwiningMap X ((coind H.subtype Y).comp H.subtype) where
  toLinearMap := F.toLinearMap.comp (supportedUnit H X).toLinearMap
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    change F (supportedUnit H X (X h v)) =
      coind H.subtype Y (h : G) (F (supportedUnit H X v))
    rw [(supportedUnit H X).isIntertwining]
    change F (coind H.subtype X (h : G) (supportedUnit H X v)) = _
    exact LinearMap.congr_fun (F.isIntertwining' (h : G)) (supportedUnit H X v)

theorem supportedTransport_injective
    (F : Equiv (coind H.subtype X) (coind H.subtype Y)) :
    Function.Injective (supportedTransport H X Y F) :=
  F.injective.comp (supportedUnit_injective H X)

variable [FiniteDimensional K V] [FiniteDimensional K W]
  [IsIrreducible (X.comp (Subgroup.inclusion hNH))]

/-- Normal evaluation vanishes wherever the inducing normal classes differ. -/
theorem evaluateNormal_eq_zero
    (hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH))))
    (A : IntertwiningMap X ((coind H.subtype Y).comp H.subtype)) (x : G)
    (hx : ¬ Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (conjugateInclusion H N hNH x)))) :
    evaluateNormal H X Y N hNH A x = 0 := by
  by_contra hn
  have hi := (IsIrreducible.injective_or_eq_zero
    (evaluateNormal H X Y N hNH A x)).resolve_right hn
  obtain ⟨e⟩ := hNormal
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (evaluateNormal H X Y N hNH A x).toLinearMap) e.toLinearEquiv.finrank_eq).mp hi
  exact hx ⟨(evaluateNormal H X Y N hNH A x).ofBijective ⟨hi, hs⟩⟩

/-- A supported injection cannot vanish on the identity coset if every outside
normal evaluation vanishes. -/
theorem evaluateOne_ne_zero
    (hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH))))
    (hOutside : ∀ x : G, x ∉ H → ¬ Nonempty
      (Equiv (X.comp (Subgroup.inclusion hNH))
        (Y.comp (conjugateInclusion H N hNH x))))
    (A : IntertwiningMap X ((coind H.subtype Y).comp H.subtype))
    (hA : Function.Injective A) : evaluateOne H X Y A ≠ 0 := by
  intro hz
  have hzv (v : V) : (A v).val 1 = 0 := by
    exact congrArg (fun f : IntertwiningMap X Y => f v) hz
  have hAv (v : V) : A v = 0 := by
    apply Subtype.ext
    funext x
    change (A v).val x = 0
    by_cases hx : x ∈ H
    · have hh := (A v).property ⟨x, hx⟩ 1
      change (A v).val (x * 1) = Y ⟨x, hx⟩ ((A v).val 1) at hh
      simpa only [mul_one, hzv, map_zero] using hh
    · have hh := evaluateNormal_eq_zero H N hNH X Y hNormal A x (hOutside x hx)
      exact congrArg (fun f : IntertwiningMap (X.comp (Subgroup.inclusion hNH))
        (Y.comp (conjugateInclusion H N hNH x)) => f v) hh
  have ht : Subsingleton V := ⟨fun v w => hA ((hAv v).trans (hAv w).symm)⟩
  let : Nontrivial (Representation.asModule (X.comp (Subgroup.inclusion hNH))) :=
    IsSimpleModule.nontrivial (MonoidAlgebra K N) _
  let : Nontrivial V :=
    (Representation.asModuleEquiv (X.comp (Subgroup.inclusion hNH))).symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (ht.elim v 0)

variable [IsIrreducible X] [IsIrreducible Y]

/-- Actual coinduction distinguishes simple extensions of one normal constituent
when the subgroup is its full inertia group. -/
theorem nonempty_equiv_of_coinduction_equiv
    (hNormal : Nonempty (Equiv (X.comp (Subgroup.inclusion hNH))
      (Y.comp (Subgroup.inclusion hNH))))
    (hOutside : ∀ x : G, x ∉ H → ¬ Nonempty
      (Equiv (X.comp (Subgroup.inclusion hNH))
        (Y.comp (conjugateInclusion H N hNH x))))
    (F : Equiv (coind H.subtype X) (coind H.subtype Y)) : Nonempty (Equiv X Y) := by
  let A := supportedTransport H X Y F
  have hn := evaluateOne_ne_zero H N hNH X Y hNormal hOutside A
    (supportedTransport_injective H X Y F)
  exact ⟨(evaluateOne H X Y A).ofBijective
    ((IsIrreducible.bijective_or_eq_zero (evaluateOne H X Y A)).resolve_right hn)⟩

end Feit.CoinductionExtensionUniqueness
