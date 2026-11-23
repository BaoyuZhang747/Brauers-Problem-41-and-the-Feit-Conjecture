import Feit.SimpleCoordinateDecompositionR12

/-! The accepted finite direct-sum trace proof with independent universes.
Only the carrier/index universe binders change; the old export is untouched.
This supplies the missing trace API for the original Type* HC endpoints. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.UniverseCharacterSumR31
open Representation

set_option Elab.async false

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [Finite G] in
/-- Trace of a genuine finite direct sum of possibly different modules. -/
theorem character_sum_of_moduleEquiv {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    [∀ i, FiniteDimensional k (W i)]
    (R : Representation k G V) (S : ∀ i, Representation k G (W i))
    (E : R.asModule ≃ₗ[MonoidAlgebra k G] (∀ i, (S i).asModule)) :
    R.character = fun g => ∑ i, (S i).character g := by
  let f (i : ι) : Representation.IntertwiningMap (S i) R :=
    (Representation.IntertwiningMap.equivLinearMapAsModule (S i) R).symm
      (E.symm.toLinearMap.comp (LinearMap.single (MonoidAlgebra k G)
        (fun i => (S i).asModule) i))
  let p (i : ι) : Representation.IntertwiningMap R (S i) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule R (S i)).symm
      ((LinearMap.proj i).comp E.toLinearMap)
  have hf (i : ι) (v : W i) : f i v =
      R.asModuleEquiv (E.symm (Pi.single i ((S i).asModuleEquiv.symm v))) := rfl
  have hp (i : ι) (v : V) : p i v =
      (S i).asModuleEquiv (E (R.asModuleEquiv.symm v) i) := rfl
  have hpf (i : ι) : (p i).toLinearMap.comp (f i).toLinearMap = 1 := by
    ext v
    simp [hf, hp]
  have hsum : ∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap = 1 := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply,
      Representation.IntertwiningMap.toLinearMap_apply, hf, hp, LinearEquiv.symm_apply_apply]
    rw [← map_sum, ← map_sum, LinearMap.sum_single_apply]
    simp
  funext g
  change LinearMap.trace k V (R g) = ∑ i, LinearMap.trace k (W i) (S i g)
  calc
    _ = LinearMap.trace k V ((R g).comp
        (∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap)) := by rw [hsum]; rfl
    _ = ∑ i : ι, LinearMap.trace k V
        ((R g).comp ((f i).toLinearMap.comp (p i).toLinearMap)) := by
      change LinearMap.trace k V ((R g) *
        (∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap)) = _
      rw [Finset.mul_sum, map_sum]
      rfl
    _ = ∑ i : ι, LinearMap.trace k (W i)
        ((p i).toLinearMap.comp ((R g).comp (f i).toLinearMap)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← (f i).isIntertwining' g, ← LinearMap.comp_assoc, hpf]
      rfl

#check character_sum_of_moduleEquiv

end Feit.UniverseCharacterSumR31
