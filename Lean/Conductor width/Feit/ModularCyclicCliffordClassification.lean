import Feit.ModularCyclicInertiaRestriction
import Feit.ModularConstituentImage

/-!
# Actual cyclic Clifford classification above a prescribed simple module

A nonzero normal intertwiner selects its actual image constituent. The simple
inertia component induces to the ambient simple module; cyclic multiplicity one
makes that component an actual extension of the prescribed normal module.
Neither an induction presentation nor a Clifford correspondence is an input.
-/

noncomputable section
namespace Feit.ModularCyclicCliffordClassification

open Representation NormalSubmoduleConjugation ModularInertiaComponent
  ModularCyclicInertiaRestriction ModularConstituentImage

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal]

/-- Every intermediate quotient embeds in the given cyclic quotient. -/
theorem intermediate_quotient_cyclic [IsCyclic (G ⧸ N)] (H : Subgroup G) :
    IsCyclic (H ⧸ N.subgroupOf H) := by
  let q := QuotientGroup.map (N.subgroupOf H) N H.subtype (le_refl _)
  have hq : Function.Injective q := by
    intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) b
    change QuotientGroup.mk (a : G) = QuotientGroup.mk (b : G) at hab
    exact (QuotientGroup.eq (s := N.subgroupOf H)).mpr
      ((QuotientGroup.eq (s := N)).mp hab)
  exact isCyclic_of_injective q hq

variable [IsAlgClosed K] [Finite G] [FiniteDimensional K V]
  [IsCyclic (G ⧸ N)] (σ : Representation K G V) [IsIrreducible σ]
  (ρ : Representation K N W) [IsIrreducible ρ]

/-- Every actual simple ambient module above the prescribed normal module is
induced from an actual extension at its exact inertia group. -/
theorem exists_inertia_extension_induction
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    ∃ S : Submodule (MonoidAlgebra K N) (NormalModule N σ),
      IsSimpleModule (MonoidAlgebra K N) S ∧
      inertia N σ S = NormalRepresentationInertia.inertia N ρ ∧
      IsIrreducible (representation N σ S) ∧
      Nonempty (Equiv (ind (inertia N σ S).subtype (representation N σ S)) σ) ∧
      Nonempty (Equiv (ρ.comp (normalEquiv N σ S).toMonoidHom)
        ((representation N σ S).comp (normalInertia N σ S).subtype)) := by
  obtain ⟨f, hf⟩ := hAbove
  let S := image N σ ρ f
  let : IsSimpleModule (MonoidAlgebra K N) S := image_simple N σ ρ f hf
  let : IsCyclic ((inertia N σ S) ⧸ normalInertia N σ S) :=
    intermediate_quotient_cyclic N (inertia N σ S)
  refine ⟨S, inferInstance, image_inertia_eq N σ ρ f hf,
    ModularInertiaSimplicity.representation_irreducible N σ S,
    ⟨ModularCliffordInduction.inductionEquiv N σ S⟩, ?_⟩
  obtain ⟨e⟩ := (restriction_equiv_and_multiplicity_one N σ S).1
  let eρ := imageEquiv N σ ρ f hf
  let e' : Equiv (ρ.comp (normalEquiv N σ S).toMonoidHom)
      (normalRepresentation N σ S) :=
    { toLinearEquiv := eρ.toLinearEquiv
      isIntertwining' n := eρ.isIntertwining' (normalEquiv N σ S n) }
  exact ⟨e'.trans e⟩

end Feit.ModularCyclicCliffordClassification
