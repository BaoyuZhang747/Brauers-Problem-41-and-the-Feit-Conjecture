import Mathlib.RingTheory.RootsOfUnity.Basic

/-! A root lift inverse to an actual residue homomorphism. Unlike an
arbitrary isomorphism of root groups, this data fixes the correspondence
used for ordinary-to-modular character comparison. Existence is not asserted:
the chosen coefficient ring must contain the required prime-to-characteristic
roots, and their actual reduction must be bijective. -/

noncomputable section
namespace Feit

universe u

/-- The actual coefficient reduction is bijective on the specified roots.
This is a splitting-system datum, not a character identity or detector input. -/
structure CompatibleResidueRootLift (O k : Type u) [CommRing O] [Field k]
    [Algebra O k] (n : ℕ) : Prop where
  reduction_bijective : Function.Bijective (restrictRootsOfUnity (algebraMap O k) n)

namespace CompatibleResidueRootLift

variable {O k K : Type u} [CommRing O] [Field k] [Algebra O k] {n : ℕ}

def reductionEquiv (r : CompatibleResidueRootLift O k n) :
    rootsOfUnity n O ≃* rootsOfUnity n k :=
  MulEquiv.ofBijective (restrictRootsOfUnity (algebraMap O k) n) r.reduction_bijective

/-- The lift is defined as the inverse of actual coefficient reduction. -/
def liftRoot (r : CompatibleResidueRootLift O k n) (z : rootsOfUnity n k) : O :=
  (((r.reductionEquiv.symm z : rootsOfUnity n O) : Oˣ) : O)

theorem reduce_liftRoot (r : CompatibleResidueRootLift O k n) (z : rootsOfUnity n k) :
    algebraMap O k (r.liftRoot z) = (z : kˣ) := by
  have h := r.reductionEquiv.apply_symm_apply z
  exact congrArg (fun a : rootsOfUnity n k => ((a : kˣ) : k)) h

theorem liftRoot_reduce (r : CompatibleResidueRootLift O k n) (z : rootsOfUnity n O) :
    r.liftRoot (restrictRootsOfUnity (algebraMap O k) n z) = (z : Oˣ) := by
  exact congrArg (fun a : rootsOfUnity n O => ((a : Oˣ) : O))
    (r.reductionEquiv.symm_apply_apply z)

/-- A total function only for mapping characteristic-polynomial root multisets.
Its values outside the required root group are irrelevant. -/
def lift (r : CompatibleResidueRootLift O k n) : k → O :=
  Function.extend (fun z : rootsOfUnity n k => ((z : kˣ) : k)) r.liftRoot (fun _ => 0)

@[simp] theorem lift_coe (r : CompatibleResidueRootLift O k n) (z : rootsOfUnity n k) :
    r.lift (z : kˣ) = r.liftRoot z :=
  (Units.val_injective.comp Subtype.val_injective).extend_apply _ _ z

theorem reduce_lift_of_pow_eq_one [NeZero n]
    (r : CompatibleResidueRootLift O k n) {a : k} (ha : a ^ n = 1) :
    algebraMap O k (r.lift a) = a := by
  let z : rootsOfUnity n k := rootsOfUnity.mkOfPowEq a ha
  change algebraMap O k (r.lift (z : kˣ)) = (z : kˣ)
  rw [r.lift_coe, r.reduce_liftRoot]

theorem lift_reduction_of_pow_eq_one [NeZero n]
    (r : CompatibleResidueRootLift O k n) {a : O} (ha : a ^ n = 1) :
    r.lift (algebraMap O k a) = a := by
  let z : rootsOfUnity n O := rootsOfUnity.mkOfPowEq a ha
  change r.lift ((restrictRootsOfUnity (algebraMap O k) n z : kˣ) : k) = (z : Oˣ)
  rw [r.lift_coe, r.liftRoot_reduce]

end CompatibleResidueRootLift
end Feit
