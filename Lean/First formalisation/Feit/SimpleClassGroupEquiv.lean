import Feit.SimpleClassAutomorphismWeights

/-! Actual group-isomorphism transport preserves representation composition
multiplicities. This supplies literal subgroup-of-subgroup coordinates without
assuming a coefficient identity. The semilinear proof follows the already
checked automorphism transport, with distinct source and target groups. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe u
variable {K G H V W : Type u} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def groupEquivPull (e : H ≃* G) (ρ : Representation K G V) : Representation K H V :=
  ρ.comp e.toMonoidHom

def compGroupEquivModule (e : H ≃* G) (ρ : Representation K G V) :
    ρ.asModule ≃ₛₗ[RingHomClass.toRingHom (MonoidAlgebra.mapDomainRingEquiv K e.symm)]
      (groupEquivPull e ρ).asModule where
  toAddEquiv := ρ.asModuleEquiv.toAddEquiv.trans
    (groupEquivPull e ρ).asModuleEquiv.symm.toAddEquiv
  map_smul' a x := by
    apply (groupEquivPull e ρ).asModuleEquiv.injective
    change ρ.asModuleEquiv (a • x) =
      (groupEquivPull e ρ).asModuleEquiv
        (MonoidAlgebra.mapDomainRingEquiv K e.symm a •
          (groupEquivPull e ρ).asModuleEquiv.symm (ρ.asModuleEquiv x))
    rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
        simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) ha hb
    | single g a =>
        rw [MonoidAlgebra.mapDomainRingEquiv_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single]
        simp [groupEquivPull]

variable [FiniteDimensional K W]

theorem multiplicity_comp_groupEquiv (e : H ≃* G) (ρ : Representation K G V)
    (τ : Representation K G W) :
    let : IsNoetherian (MonoidAlgebra K G) τ.asModule := isNoetherian_of_tower K inferInstance
    let : IsArtinian (MonoidAlgebra K G) τ.asModule := isArtinian_of_tower K inferInstance
    let : IsNoetherian (MonoidAlgebra K H) (groupEquivPull e τ).asModule :=
      isNoetherian_of_tower K inferInstance
    let : IsArtinian (MonoidAlgebra K H) (groupEquivPull e τ).asModule :=
      isArtinian_of_tower K inferInstance
    CompositionMultiplicity.multiplicity (R := MonoidAlgebra K G) ρ.asModule τ.asModule =
      CompositionMultiplicity.multiplicity (R := MonoidAlgebra K H)
        (groupEquivPull e ρ).asModule (groupEquivPull e τ).asModule := by
  let : IsNoetherian (MonoidAlgebra K G) τ.asModule := isNoetherian_of_tower K inferInstance
  let : IsArtinian (MonoidAlgebra K G) τ.asModule := isArtinian_of_tower K inferInstance
  let : IsNoetherian (MonoidAlgebra K H) (groupEquivPull e τ).asModule :=
    isNoetherian_of_tower K inferInstance
  let : IsArtinian (MonoidAlgebra K H) (groupEquivPull e τ).asModule :=
    isArtinian_of_tower K inferInstance
  exact CompositionMultiplicity.multiplicity_semilinear
    (MonoidAlgebra.mapDomainRingEquiv K e.symm)
    (compGroupEquivModule e ρ) (compGroupEquivModule e τ)

end Feit.SimpleRepresentationClasses

