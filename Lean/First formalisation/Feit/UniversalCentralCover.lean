import Mathlib.GroupTheory.IsPerfect
import Mathlib.Algebra.Group.End

/-!
# Unique automorphism lifts through a universal central cover

The universal property below quantifies over actual central extensions and
actual homomorphisms. From it we construct the unique automorphism lifting
each automorphism of the quotient and prove that these lifts form an injective
homomorphism. Existence of universal central covers is not asserted here.

This supplies the universal-property argument used in round-08
`red:components`; it does not construct the component or wreath-product data.
-/

noncomputable section

namespace Feit

universe u

variable {T S : Type u} [Group T] [Group S]

/-- The literal universal property among central extensions in this universe. -/
def UniversalCentralExtensionProperty (π : T →* S) : Prop :=
  ∀ (E : Type u) [Group E] (p : E →* S), Function.Surjective p →
    p.ker ≤ Subgroup.center E → ∃! f : T →* E, p.comp f = π

/-- A perfect central cover together with its universal mapping property.
No existence of an inhabitant is assumed by a global axiom. -/
structure UniversalPerfectCentralCover (T S : Type u) [Group T] [Group S] where
  projection : T →* S
  surjective : Function.Surjective projection
  central_kernel : projection.ker ≤ Subgroup.center T
  perfect : Group.IsPerfect T
  universal : UniversalCentralExtensionProperty projection

namespace UniversalPerfectCentralCover

variable (C : UniversalPerfectCentralCover T S)

/-- Twist the target projection by an automorphism and apply universality. -/
theorem existsUnique_lift (α : MulAut S) :
    ∃! f : T →* T, C.projection.comp f = α.toMonoidHom.comp C.projection := by
  let p : T →* S := α.symm.toMonoidHom.comp C.projection
  have hp : Function.Surjective p := α.symm.surjective.comp C.surjective
  have hc : p.ker ≤ Subgroup.center T := by
    intro t ht
    apply C.central_kernel
    change C.projection t = 1
    apply α.symm.injective
    simpa [p, MonoidHom.mem_ker] using ht
  obtain ⟨f, hf, huniq⟩ := C.universal T p hp hc
  refine ⟨f, ?_, ?_⟩
  · ext t
    have hh := congrArg (fun q : T →* S => α (q t)) hf
    simpa [p] using hh
  · intro g hg
    apply huniq
    ext t
    have hh := congrArg (fun q : T →* S => α.symm (q t)) hg
    simpa [p] using hh

/-- The unique homomorphism lifting a quotient automorphism. -/
def liftHom (α : MulAut S) : T →* T :=
  Classical.choose (C.existsUnique_lift α).exists

theorem projection_liftHom (α : MulAut S) :
    C.projection.comp (C.liftHom α) = α.toMonoidHom.comp C.projection :=
  Classical.choose_spec (C.existsUnique_lift α).exists

@[simp] theorem projection_liftHom_apply (α : MulAut S) (t : T) :
    C.projection (C.liftHom α t) = α (C.projection t) :=
  congrArg (fun q : T →* S => q t) (C.projection_liftHom α)

theorem liftHom_unique (α : MulAut S) (f : T →* T)
    (hf : C.projection.comp f = α.toMonoidHom.comp C.projection) :
    f = C.liftHom α :=
  (C.existsUnique_lift α).unique hf (C.projection_liftHom α)

@[simp] theorem liftHom_one : C.liftHom 1 = MonoidHom.id T := by
  symm
  apply C.liftHom_unique
  ext t
  rfl

theorem liftHom_mul (α β : MulAut S) :
    C.liftHom (α * β) = (C.liftHom α).comp (C.liftHom β) := by
  symm
  apply C.liftHom_unique
  ext t
  simp

/-- The inverse lift is the lift of the inverse automorphism. -/
def liftEquiv (α : MulAut S) : MulAut T where
  toFun := C.liftHom α
  invFun := C.liftHom α⁻¹
  left_inv t := by
    have h := congrArg (fun f : T →* T => f t) (C.liftHom_mul α⁻¹ α)
    simpa using h.symm
  right_inv t := by
    have h := congrArg (fun f : T →* T => f t) (C.liftHom_mul α α⁻¹)
    simpa using h.symm
  map_mul' := (C.liftHom α).map_mul

@[simp] theorem liftEquiv_apply (α : MulAut S) (t : T) :
    C.liftEquiv α t = C.liftHom α t := rfl

/-- Unique lifts form a genuine homomorphism of automorphism groups. -/
def automorphismLift : MulAut S →* MulAut T where
  toFun := C.liftEquiv
  map_one' := by
    ext t
    simp
  map_mul' α β := by
    ext t
    exact congrArg (fun f : T →* T => f t) (C.liftHom_mul α β)

/-- The lifted automorphism induces precisely the prescribed quotient action. -/
theorem automorphismLift_projection (α : MulAut S) (t : T) :
    C.projection (C.automorphismLift α t) = α (C.projection t) :=
  C.projection_liftHom_apply α t

/-- Surjectivity of the cover makes the lift homomorphism injective. -/
theorem automorphismLift_injective : Function.Injective C.automorphismLift := by
  intro α β h
  ext s
  obtain ⟨t, rfl⟩ := C.surjective s
  rw [← C.automorphismLift_projection α t, ← C.automorphismLift_projection β t, h]

end UniversalPerfectCentralCover
end Feit
