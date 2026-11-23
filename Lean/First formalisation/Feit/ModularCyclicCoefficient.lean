import Feit.IsotypicMultiplicity
import Feit.ModularCyclicCliffordClassification
import Feit.ModularCoefficientHom
import Feit.SimpleRepresentationClasses

/-! For cyclic normal quotient, every actual simple ambient representation
above a prescribed simple normal representation has actual JH coefficient one.
The normal constituent need not be invariant under the whole ambient group. -/

noncomputable section
namespace Feit.ModularCyclicCoefficient

open Representation NormalSubmoduleConjugation ModularInertiaComponent
  ModularCyclicInertiaRestriction ModularConstituentRepresentation
  ModularConstituentImage CompositionMultiplicity

universe u
variable {K G V W : Type u} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (σ : Representation K G V) [IsIrreducible σ]

set_option backward.isDefEq.respectTransparency false in
/-- Cyclic inertia multiplicity one identifies the literal normal isotypic
component with one copy of its prescribed simple submodule. -/
def componentEquiv (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
    [IsSimpleModule (MonoidAlgebra K N) S] :
    component N σ S ≃ₗ[MonoidAlgebra K N] S := by
  let : IsCyclic ((inertia N σ S) ⧸ normalInertia N σ S) :=
    ModularCyclicCliffordClassification.intermediate_quotient_cyclic N (inertia N σ S)
  let e := (restriction_equiv_and_multiplicity_one N σ S).1.some
  let E : Equiv (constituent N σ S) (constituent N σ (component N σ S)) :=
    { toLinearEquiv := e.toLinearEquiv
      isIntertwining' n := by
        have ha : (representation N σ S)
            ((normalInertia N σ S).subtype ((normalEquiv N σ S).symm n)) =
            (constituent N σ (component N σ S)) n := rfl
        have he := e.isIntertwining' ((normalEquiv N σ S).symm n)
        change e.toLinearMap.comp (normalRepresentation N σ S
          ((normalEquiv N σ S).symm n)) =
          ((representation N σ S)
            ((normalInertia N σ S).subtype ((normalEquiv N σ S).symm n))).comp e.toLinearMap at he
        rw [ha] at he
        simpa only [normalRepresentation, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using he }
  exact ((moduleEquiv N σ (component N σ S)).symm.trans
    ((SimpleRepresentationClasses.moduleEquivOfEquiv E.symm).trans (moduleEquiv N σ S)))

variable (ρ : Representation K N W) [IsIrreducible ρ]

/-- Actual occurrence gives coefficient one, without a whole-group invariance premise. -/
theorem coefficient_eq_one
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    ModularCoefficientHom.coefficient N ρ σ = 1 := by
  obtain ⟨f, hf⟩ := hAbove
  let S := image N σ ρ f
  let : IsSimpleModule (MonoidAlgebra K N) S := image_simple N σ ρ f hf
  let : IsSemisimpleModule (MonoidAlgebra K N) (NormalModule N σ) :=
    ModularCliffordRestriction.restriction_semisimple N σ
  let e := imageModuleEquiv N σ ρ f hf
  have hC : isotypicComponent (MonoidAlgebra K N) (NormalModule N σ) ρ.asModule =
      component N σ S := e.isotypicComponent_eq
  apply multiplicity_eq_one_of_isotypic_equiv ρ.asModule (NormalModule N σ)
  exact (LinearEquiv.ofEq _ _ hC).trans ((componentEquiv N σ S).trans e.symm)

omit [IsAlgClosed K] [Finite G] [IsCyclic (G ⧸ N)] in
/-- In the absence of occurrence the actual coefficient is zero. -/
theorem coefficient_eq_zero
    (hAbove : ¬ ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    ModularCoefficientHom.coefficient N ρ σ = 0 := by
  let : IsSemisimpleModule (MonoidAlgebra K N) (NormalModule N σ) :=
    ModularCliffordRestriction.restriction_semisimple N σ
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨f, hf⟩ := nonzeroHom_of_positive_multiplicity ρ.asModule h
  apply hAbove
  let e := IntertwiningMap.equivLinearMapAsModule ρ (σ.comp N.subtype)
  refine ⟨e.symm f, fun hz => hf ?_⟩
  simpa using congrArg e hz

end Feit.ModularCyclicCoefficient
