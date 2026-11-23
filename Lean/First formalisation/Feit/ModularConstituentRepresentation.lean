import Feit.ModularInertiaComponent
import Feit.NormalRepresentationInertia

/-!
# Literal normal constituents as representations

The representation on a normal submodule has exactly its original group-algebra
module. This identifies the submodule-class inertia with representation-class
inertia and supplies actual constituent inclusions into the isotypic component.
-/

noncomputable section
namespace Feit.ModularConstituentRepresentation

open Representation NormalSubmoduleConjugation NormalConstituentTransport

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))

/-- The literal normal action on the prescribed submodule. -/
abbrev constituent := (Subrepresentation.ofSubmodule' S).toRepresentation

/-- The actual normal intertwiner including the constituent in the restriction. -/
def inclusion : IntertwiningMap (constituent N σ S) (σ.comp N.subtype) where
  toLinearMap := (Subrepresentation.ofSubmodule' S).toSubmodule.subtype
  isIntertwining' _ := rfl

/-- The constituent's group-algebra module is the given submodule itself. -/
def moduleEquiv : Representation.asModule (constituent N σ S) ≃ₗ[MonoidAlgebra K N] S :=
  LinearEquiv.ofBijective
    ((IntertwiningMap.equivLinearMapAsModule (constituent N σ S) (σ.comp N.subtype)
      (inclusion N σ S)).codRestrict S (fun v => v.property))
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun x => ⟨x, rfl⟩⟩

omit [N.Normal] in
theorem constituent_irreducible [IsSimpleModule (MonoidAlgebra K N) S] :
    IsIrreducible (constituent N σ S) := by
  apply (irreducible_iff_isSimpleModule_asModule _).mpr
  exact (moduleEquiv N σ S).isSimpleModule_iff.mpr inferInstance

/-- A normal-module isomorphism is the corresponding actual representation equivalence. -/
def equivOfModuleEquiv {T : Submodule (MonoidAlgebra K N) (NormalModule N σ)}
    (e : S ≃ₗ[MonoidAlgebra K N] T) : Equiv (constituent N σ S) (constituent N σ T) := by
  let f := (moduleEquiv N σ S).trans (e.trans (moduleEquiv N σ T).symm)
  let A := (IntertwiningMap.equivLinearMapAsModule
    (constituent N σ S) (constituent N σ T)).symm f.toLinearMap
  exact A.ofBijective f.bijective

set_option backward.isDefEq.respectTransparency false in
/-- Ambient translation identifies the original constituent with the conjugated
normal action on its translated submodule. -/
def moveEquiv (g : G) : Equiv (constituent N σ S)
    (NormalRepresentationInertia.conjugate N
      (constituent N σ (conjugate N σ g S)) g) where
  __ := move N σ g S
  isIntertwining' n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change σ g (σ (n : G) x.val) = σ (g * (n : G) * g⁻¹) (σ g x.val)
    simp only [← Module.End.mul_apply, ← map_mul]
    congr 2
    group

/-- The literal submodule inertia equals the actual representation-class inertia. -/
theorem inertia_eq [IsSimpleModule (MonoidAlgebra K N) S] :
    ModularInertiaComponent.inertia N σ S =
      NormalRepresentationInertia.inertia N (constituent N σ S) := by
  ext g
  rw [ModularInertiaComponent.mem_inertia_iff, NormalRepresentationInertia.mem_inertia]
  constructor
  · rintro ⟨e⟩
    exact ⟨(moveEquiv N σ S g).trans
      (NormalRepresentationInertia.conjugateEquiv N
        (equivOfModuleEquiv N σ (conjugate N σ g S) e) g)⟩
  · rintro ⟨e⟩
    have h := (NormalRepresentationInertia.conjugateEquiv N
      (e.symm.trans (moveEquiv N σ S g)) g⁻¹)
    rw [NormalRepresentationInertia.conjugate_conjugate,
      mul_inv_cancel, NormalRepresentationInertia.conjugate_one] at h
    rw [NormalRepresentationInertia.conjugate_conjugate,
      mul_inv_cancel, NormalRepresentationInertia.conjugate_one] at h
    let A := IntertwiningMap.equivLinearMapAsModule _ _ h.symm.toIntertwiningMap
    exact ⟨(moduleEquiv N σ (conjugate N σ g S)).symm.trans
      ((LinearEquiv.ofBijective A h.symm.bijective).trans (moduleEquiv N σ S))⟩

end Feit.ModularConstituentRepresentation
