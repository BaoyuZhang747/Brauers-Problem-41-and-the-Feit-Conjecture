import Feit.UniversalProductCover

/-!
# Universal covers of perfect intermediate central extensions

If a universal perfect central cover of `S` maps onto a central extension `N`
of `S`, its map to `N` is itself universal. For an arbitrary extension `E → N`,
the proof works in the perfect derived subgroup of `E`; there the composite
map to `S` has central kernel. This supplies the missing universal property
for the actual component product cover and hence its unique automorphism lifts.
-/

noncomputable section

namespace Feit

namespace UniversalPerfectCentralCover

universe u
variable {T N S : Type u} [Group T] [Group N] [Group S]

theorem intermediate_projection_surjective (C : UniversalPerfectCentralCover T S)
    (f : T →* N) (q : N →* S) (hcompat : q.comp f = C.projection) :
    Function.Surjective q := by
  intro s
  obtain ⟨t, ht⟩ := C.surjective s
  exact ⟨f t, (congrArg (fun r : T →* S => r t) hcompat).trans ht⟩

theorem intermediate_cover_central_kernel (C : UniversalPerfectCentralCover T S)
    (f : T →* N) (q : N →* S) (hcompat : q.comp f = C.projection) :
    f.ker ≤ Subgroup.center T := by
  intro t ht
  apply C.central_kernel
  change C.projection t = 1
  rw [← hcompat]
  change q (f t) = 1
  rw [show f t = 1 from ht, map_one]

/-- Universality over the intermediate group is a theorem, rather than an
extra field attached to the constructed central product cover. -/
theorem universal_over_intermediate (C : UniversalPerfectCentralCover T S)
    (f : T →* N) (hf : Function.Surjective f) (q : N →* S)
    (hqcentral : q.ker ≤ Subgroup.center N) (hcompat : q.comp f = C.projection) :
    UniversalCentralExtensionProperty f := by
  let : Group.IsPerfect T := C.perfect
  let : Group.IsPerfect N := Group.IsPerfect.ofSurjective (f := f) hf
  have hq := C.intermediate_projection_surjective f q hcompat
  intro E _ p hp hpcentral
  let : Group.IsPerfect (commutator E) := derived_isPerfect_of_central_surjection p hp hpcentral
  let r : commutator E →* N := p.comp (commutator E).subtype
  have hr : Function.Surjective r := derived_projection_surjective p hp
  have hrcentral : r.ker ≤ Subgroup.center (commutator E) :=
    derived_projection_central_kernel p hpcentral
  have hqrcentral : (q.comp r).ker ≤ Subgroup.center (commutator E) := by
    intro d hd
    apply comap_center_le_center_of_perfect r hrcentral
    exact hqcentral hd
  obtain ⟨g, hg, _⟩ := C.universal (commutator E) (q.comp r) (hq.comp hr) hqrcentral
  let F : T →* E := (commutator E).subtype.comp g
  have hF : p.comp F = f := by
    apply perfect_lift_unique q hqcentral
    exact hg.trans hcompat.symm
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  exact perfect_lift_unique p hpcentral F' F (hF'.trans hF.symm)

/-- The actual compatible surjection is promoted to a universal perfect
central cover using the proved intermediate-cover theorem. -/
def overIntermediate (C : UniversalPerfectCentralCover T S)
    (f : T →* N) (hf : Function.Surjective f) (q : N →* S)
    (hqcentral : q.ker ≤ Subgroup.center N) (hcompat : q.comp f = C.projection) :
    UniversalPerfectCentralCover T N where
  projection := f
  surjective := hf
  central_kernel := C.intermediate_cover_central_kernel f q hcompat
  perfect := C.perfect
  universal := C.universal_over_intermediate f hf q hqcentral hcompat

end UniversalPerfectCentralCover

section ComponentAutomorphisms

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {N : Type u} [Group N]
    {T S : ι → Type u} [∀ i, Group (T i)] [∀ i, Group (S i)]

/-- Any compatible surjective product map supplied by the actual component
construction has the required universal property over `N`. -/
def componentUniversalCoverOfMap
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i))
    (F : (∀ i, T i) →* N) (hF : Function.Surjective F)
    (φ : N →* ∀ i, S i) (hcentral : φ.ker ≤ Subgroup.center N)
    (hcompat : φ.comp F = MonoidHom.piMap (fun i => (C i).projection)) :
    UniversalPerfectCentralCover (∀ i, T i) N :=
  (productUniversalPerfectCentralCover C).overIntermediate F hF φ hcentral hcompat

/-- The existing component construction supplies a cover whose universality
is now derived, rather than assumed. -/
theorem exists_component_universal_cover [Group.IsPerfect N]
    (φ : N →* ∀ i, S i) (hφ : Function.Surjective φ)
    (hc : φ.ker ≤ Subgroup.center N)
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i)) :
    ∃ U : UniversalPerfectCentralCover (∀ i, T i) N,
      φ.comp U.projection = MonoidHom.piMap (fun i => (C i).projection) := by
  let : ∀ i, Group.IsPerfect (T i) := fun i => (C i).perfect
  let : ∀ i, Group.IsPerfect (S i) := fun i =>
    Group.IsPerfect.ofSurjective (f := (C i).projection) (C i).surjective
  obtain ⟨F, hF, _hFcentral, hcompat⟩ := exists_product_universal_central_cover φ hφ hc C
  exact ⟨componentUniversalCoverOfMap C F hF φ hc hcompat, hcompat⟩

/-- The unique automorphism lifts for the concrete compatible component map
form an injective homomorphism into the automorphisms of the actual product. -/
def componentAutomorphismLift
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i))
    (F : (∀ i, T i) →* N) (hF : Function.Surjective F)
    (φ : N →* ∀ i, S i) (hcentral : φ.ker ≤ Subgroup.center N)
    (hcompat : φ.comp F = MonoidHom.piMap (fun i => (C i).projection)) :
    MulAut N →* MulAut (∀ i, T i) :=
  (componentUniversalCoverOfMap C F hF φ hcentral hcompat).automorphismLift

theorem componentAutomorphismLift_injective
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i))
    (F : (∀ i, T i) →* N) (hF : Function.Surjective F)
    (φ : N →* ∀ i, S i) (hcentral : φ.ker ≤ Subgroup.center N)
    (hcompat : φ.comp F = MonoidHom.piMap (fun i => (C i).projection)) :
    Function.Injective (componentAutomorphismLift C F hF φ hcentral hcompat) :=
  (componentUniversalCoverOfMap C F hF φ hcentral hcompat).automorphismLift_injective

theorem componentAutomorphismLift_projection
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i))
    (F : (∀ i, T i) →* N) (hF : Function.Surjective F)
    (φ : N →* ∀ i, S i) (hcentral : φ.ker ≤ Subgroup.center N)
    (hcompat : φ.comp F = MonoidHom.piMap (fun i => (C i).projection))
    (α : MulAut N) (t : ∀ i, T i) :
    F (componentAutomorphismLift C F hF φ hcentral hcompat α t) = α (F t) :=
  (componentUniversalCoverOfMap C F hF φ hcentral hcompat).automorphismLift_projection α t

/-- Uniqueness holds among all homomorphisms lifting the given automorphism,
not only among choices made by the construction. -/
theorem componentAutomorphismLift_unique
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i))
    (F : (∀ i, T i) →* N) (hF : Function.Surjective F)
    (φ : N →* ∀ i, S i) (hcentral : φ.ker ≤ Subgroup.center N)
    (hcompat : φ.comp F = MonoidHom.piMap (fun i => (C i).projection))
    (α : MulAut N) (f : (∀ i, T i) →* ∀ i, T i)
    (hf : F.comp f = α.toMonoidHom.comp F) :
    f = (componentAutomorphismLift C F hF φ hcentral hcompat α).toMonoidHom :=
  (componentUniversalCoverOfMap C F hF φ hcentral hcompat).liftHom_unique α f hf

end ComponentAutomorphisms

end Feit
