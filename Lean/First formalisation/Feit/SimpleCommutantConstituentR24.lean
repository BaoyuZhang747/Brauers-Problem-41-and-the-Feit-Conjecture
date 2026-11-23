import Feit.SimplePrimitiveRangeEquivalenceR18

/-! An actual irreducible constituent in a representation whose full commutant
is simple is equivalent to an already selected primitive range. Maschke gives
a retraction of the occurrence map; the simple-ring cross-corner argument
then gives a nonzero compression. No matrix decomposition or new primitive
is selected. -/
noncomputable section
namespace Feit.SimpleCommutantConstituentR24
open Representation PrimitiveIdempotentR2

variable {K G V U A : Type*} [Field K] [Group G] [Finite G]
  [NeZero (Nat.card G : K)] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [Ring A] [IsSimpleRing A]
  (rho : Representation K G V) (Phi : A ≃+* IntertwiningMap rho rho)
  (pi : A) (hpi : IsPrimitive pi)
  (tau : Representation K G U) [IsIrreducible tau]
  (f : IntertwiningMap tau rho) (hf : f ≠ 0)

include hpi hf in
/-- The comparison retains the original occurrence map and the selected pi.
The resulting equivalence can be chosen before all later coefficient returns. -/
theorem exists_equiv_selected_range :
    ∃ a : A, ∃ t : Representation.Equiv tau (Phi pi).range.toRepresentation,
      ∀ x, (t x : V) = Phi pi (Phi a (f x)) := by
  let fm : tau.asModule →ₗ[MonoidAlgebra K G] rho.asModule :=
    IntertwiningMap.equivLinearMapAsModule tau rho f
  have hfi : Function.Injective fm :=
    (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  obtain ⟨gm, hgm⟩ := MonoidAlgebra.exists_leftInverse_of_injective
    fm (LinearMap.ker_eq_bot.mpr hfi)
  let g : IntertwiningMap rho tau :=
    (IntertwiningMap.equivLinearMapAsModule rho tau).symm gm
  have hgf (x : U) : g (f x) = x := LinearMap.congr_fun hgm x
  have hfg : f.comp g ≠ 0 := by
    intro hz
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun v : IntertwiningMap rho rho => v (f x)) hz
    change f (g (f x)) = 0 at hx
    change f x = 0
    exact (congrArg f (hgf x)).symm.trans hx
  have he : Phi.symm (f.comp g) ≠ 0 := by
    intro hz
    apply hfg
    simpa only [Phi.apply_symm_apply, map_zero] using congrArg Phi hz
  obtain ⟨a, ha⟩ := SimpleRingCrossCornerR18.exists_cross_corner
    (Phi.symm (f.comp g)) pi he hpi.ne_zero
  have hprod : Phi pi * Phi a * (f.comp g) ≠ 0 := by
    intro hz
    apply ha
    apply Phi.injective
    simpa only [map_mul, Phi.apply_symm_apply, map_zero] using hz
  let t : IntertwiningMap tau (Phi pi).range.toRepresentation :=
    { toLinearMap := (Phi pi).toLinearMap.rangeRestrict.comp
        ((Phi a).toLinearMap.comp f.toLinearMap)
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change Phi pi (Phi a (f (tau g x))) = rho g (Phi pi (Phi a (f x)))
        rw [f.isIntertwining, (Phi a).isIntertwining, (Phi pi).isIntertwining] }
  have ht : t ≠ 0 := by
    intro hz
    apply hprod
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun v : IntertwiningMap tau (Phi pi).range.toRepresentation =>
      (v (g x) : V)) hz
    change Phi pi (Phi a (f (g x))) = 0 at hx ⊢
    exact hx
  letI := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv
    rho Phi pi hpi
  exact ⟨a, t.ofBijective ((IsIrreducible.bijective_or_eq_zero t).resolve_right ht),
    fun _ => rfl⟩

end Feit.SimpleCommutantConstituentR24
