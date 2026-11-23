import Feit.ModularConstituentRepresentation
import Feit.ModularCliffordInduction
import Feit.ModularCyclicMultiplicity

/-!
# Cyclic inertia components are actual extensions

The actual simple inertia component contains the prescribed normal constituent.
Its class-invariance supplies cyclic extension, so the proved cyclic Hom argument
makes the component's normal restriction equivalent to that constituent.
-/

noncomputable section
namespace Feit.ModularCyclicInertiaRestriction

open Representation NormalSubmoduleConjugation ModularInertiaComponent
  ModularConstituentRepresentation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
  [IsSimpleModule (MonoidAlgebra K N) S]

/-- The actual normal subgroup inside the inertia group. -/
abbrev normalInertia := N.subgroupOf (inertia N σ S)

/-- Its canonical identification with the original normal subgroup. -/
def normalEquiv : normalInertia N σ S ≃* N :=
  Subgroup.subgroupOfEquivOfLe (normal_le_inertia N σ S)

/-- The prescribed normal constituent expressed inside its actual inertia group. -/
abbrev normalRepresentation := (constituent N σ S).comp (normalEquiv N σ S).toMonoidHom

theorem normalRepresentation_irreducible : IsIrreducible (normalRepresentation N σ S) := by
  let : IsIrreducible (constituent N σ S) := constituent_irreducible N σ S
  exact (Feit.isIrreducible_comp_iff_of_surjective (constituent N σ S)
    (normalEquiv N σ S).toMonoidHom (normalEquiv N σ S).surjective).mpr inferInstance

/-- Literal normal-class invariance inside its inertia subgroup. -/
theorem normalRepresentation_invariant (g : inertia N σ S) :
    Nonempty (Equiv (normalRepresentation N σ S)
      ((normalRepresentation N σ S).comp
        (Feit.conjugationAction (normalInertia N σ S) g).toMonoidHom)) := by
  have hg : (g : G) ∈ NormalRepresentationInertia.inertia N (constituent N σ S) := by
    rw [← ModularConstituentRepresentation.inertia_eq N σ S]
    exact g.property
  obtain ⟨e⟩ := hg
  refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun n => ?_)⟩
  exact e.isIntertwining' (normalEquiv N σ S n)

/-- The genuine constituent inclusion into the inertia component. -/
def normalInclusion : IntertwiningMap (normalRepresentation N σ S)
    ((representation N σ S).comp (normalInertia N σ S).subtype) where
  toLinearMap :=
    { toFun := fun v => ⟨v.val, S.le_isotypicComponent v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' _ := rfl

theorem normalInclusion_ne_zero : normalInclusion N σ S ≠ 0 := by
  intro h
  let : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra K N) S
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  have hh := congrArg (fun f => (f (show (Subrepresentation.ofSubmodule' S).toSubmodule from v)).val) h
  exact hv (Subtype.ext hh)

variable [IsAlgClosed K] [Finite G] [FiniteDimensional K V] [IsIrreducible σ]
  [IsCyclic ((inertia N σ S) ⧸ normalInertia N σ S)]

/-- The actual simple inertia correspondent restricts with multiplicity one. -/
theorem restriction_equiv_and_multiplicity_one :
    Nonempty (Equiv (normalRepresentation N σ S)
      ((representation N σ S).comp (normalInertia N σ S).subtype)) ∧
      Module.finrank K (IntertwiningMap (normalRepresentation N σ S)
        ((representation N σ S).comp (normalInertia N σ S).subtype)) = 1 := by
  let : IsIrreducible (normalRepresentation N σ S) := normalRepresentation_irreducible N σ S
  let : IsIrreducible (representation N σ S) :=
    ModularInertiaSimplicity.representation_irreducible N σ S
  exact ModularCyclicMultiplicity.invariant_normal_multiplicity_one
    (normalInertia N σ S) (representation N σ S) (normalRepresentation N σ S)
    (normalRepresentation_invariant N σ S) ⟨normalInclusion N σ S, normalInclusion_ne_zero N σ S⟩

end Feit.ModularCyclicInertiaRestriction
