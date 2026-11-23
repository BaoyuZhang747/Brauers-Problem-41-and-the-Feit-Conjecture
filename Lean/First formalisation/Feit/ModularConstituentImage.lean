import Feit.ModularConstituentRepresentation

/-!
# The actual image constituent of a prescribed nonzero normal intertwiner

This keeps the chosen simple normal representation fixed while selecting its
literal image inside an ambient restriction. The image has the same actual
representation class and therefore exactly the same inertia subgroup.
-/

noncomputable section
namespace Feit.ModularConstituentImage

open Representation NormalSubmoduleConjugation ModularConstituentRepresentation

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  (ρ : Representation K N W) [IsIrreducible ρ]
  (f : IntertwiningMap ρ (σ.comp N.subtype)) (hf : f ≠ 0)

/-- The prescribed constituent's literal image in the normal restriction. -/
def image : Submodule (MonoidAlgebra K N) (NormalModule N σ) :=
  (IntertwiningMap.equivLinearMapAsModule ρ (σ.comp N.subtype) f).range

/-- Simplicity makes the nonzero normal map an isomorphism onto its image. -/
def imageModuleEquiv : Representation.asModule ρ ≃ₗ[MonoidAlgebra K N] image N σ ρ f := by
  let A := IntertwiningMap.equivLinearMapAsModule ρ (σ.comp N.subtype) f
  have hi : Function.Injective A :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  exact LinearEquiv.ofBijective A.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), by
      intro y
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩⟩

include hf in
omit [N.Normal] in
theorem image_simple : IsSimpleModule (MonoidAlgebra K N) (image N σ ρ f) :=
  (imageModuleEquiv N σ ρ f hf).isSimpleModule_iff.mp inferInstance

/-- The given representation is equivalent to the action on its actual image. -/
def imageEquiv : Equiv ρ (constituent N σ (image N σ ρ f)) := by
  let e := (imageModuleEquiv N σ ρ f hf).trans (moduleEquiv N σ (image N σ ρ f)).symm
  let A := (IntertwiningMap.equivLinearMapAsModule ρ (constituent N σ (image N σ ρ f))).symm
    e.toLinearMap
  exact A.ofBijective e.bijective

include hf in
theorem image_inertia_eq : ModularInertiaComponent.inertia N σ (image N σ ρ f) =
    NormalRepresentationInertia.inertia N ρ := by
  let : IsSimpleModule (MonoidAlgebra K N) (image N σ ρ f) := image_simple N σ ρ f hf
  rw [ModularConstituentRepresentation.inertia_eq]
  exact (NormalRepresentationInertia.inertia_eq_of_equiv N ρ (imageEquiv N σ ρ f hf)).symm

end Feit.ModularConstituentImage
