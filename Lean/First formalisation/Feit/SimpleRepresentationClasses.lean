import Feit.RegularSimpleClasses
import Feit.GroupAlgebraRepresentation

/-! A finite, nonredundant family of actual simple representations of a finite
group. Coverage is derived from the regular group algebra, in any characteristic. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation

universe u
variable {K G V W : Type u} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

def moduleEquivOfEquiv (e : Equiv ρ σ) : ρ.asModule ≃ₗ[MonoidAlgebra K G] σ.asModule where
  toLinearMap := IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv

def equivOfModuleEquiv (e : ρ.asModule ≃ₗ[MonoidAlgebra K G] σ.asModule) : Equiv ρ σ := by
  let f := (IntertwiningMap.equivLinearMapAsModule ρ σ).symm e.toLinearMap
  exact { toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap e.bijective
          isIntertwining' := f.isIntertwining' }

variable (K G) [Finite G]

instance regular_noetherian : IsNoetherian (MonoidAlgebra K G) (MonoidAlgebra K G) :=
  isNoetherian_of_tower K inferInstance

instance regular_artinian : IsArtinian (MonoidAlgebra K G) (MonoidAlgebra K G) :=
  isArtinian_of_tower K inferInstance

abbrev Class := RegularSimpleClasses.Class (MonoidAlgebra K G)
abbrev Carrier (c : Class K G) := RegularSimpleClasses.Carrier (MonoidAlgebra K G) c

instance (c : Class K G) : FiniteDimensional K (Carrier K G c) := inferInstance

abbrev representation (c : Class K G) : Representation K G (Carrier K G c) :=
  GroupAlgebraRepresentation.representation (K := K) (G := G)

instance (c : Class K G) : IsIrreducible (representation K G c) := inferInstance

theorem class_eq_iff (c d : Class K G) :
    c = d ↔ Nonempty (Equiv (representation K G c) (representation K G d)) := by
  constructor
  · rintro rfl
    exact ⟨Representation.Equiv.refl _⟩
  · rintro ⟨e⟩
    apply (RegularSimpleClasses.class_eq_iff _ c d).mpr
    exact ⟨(GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)).symm.trans
      ((moduleEquivOfEquiv e).trans
        (GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)))⟩

variable {K G}

/-- Every actual simple representation occurs exactly once up to equivalence. -/
theorem exists_unique_equiv (ρ : Representation K G V) [IsIrreducible ρ] :
    ∃! c : Class K G, Nonempty (Equiv ρ (representation K G c)) := by
  obtain ⟨c, ⟨e⟩⟩ := RegularSimpleClasses.exists_carrier_equiv (MonoidAlgebra K G) ρ.asModule
  have hc : Equiv ρ (representation K G c) := equivOfModuleEquiv
    (e.trans (GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)).symm)
  refine ⟨c, ⟨hc⟩, ?_⟩
  rintro d ⟨hd⟩
  exact (class_eq_iff K G d c).mpr ⟨hd.symm.trans hc⟩

def classOf (ρ : Representation K G V) [IsIrreducible ρ] : Class K G :=
  (exists_unique_equiv ρ).choose

def equivClassOf (ρ : Representation K G V) [IsIrreducible ρ] :
    Equiv ρ (representation K G (classOf ρ)) :=
  (exists_unique_equiv ρ).choose_spec.1.some

theorem classOf_eq_of_equiv (ρ : Representation K G V) (σ : Representation K G W)
    [IsIrreducible ρ] [IsIrreducible σ] (e : Equiv ρ σ) : classOf ρ = classOf σ :=
  (class_eq_iff K G _ _).mpr ⟨(equivClassOf ρ).symm.trans (e.trans (equivClassOf σ))⟩

@[simp] theorem classOf_representation (c : Class K G) :
    classOf (representation K G c) = c :=
  (class_eq_iff K G _ _).mpr ⟨(equivClassOf (representation K G c)).symm⟩

end Feit.SimpleRepresentationClasses
