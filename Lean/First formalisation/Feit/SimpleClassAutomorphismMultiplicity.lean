import Feit.SimpleClassAutomorphisms
import Feit.CompositionMultiplicitySemilinear

/-! Actual composition multiplicities are equivariant for group-automorphism
pullback. This supplies the conjugation action used in integral basic sets. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe u
variable {K G V W : Type u} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def pullModuleEquiv (φ : MulAut G) (ρ : Representation K G V) :
    ρ.asModule ≃ₛₗ[RingHomClass.toRingHom (MonoidAlgebra.mapDomainRingEquiv K φ)]
      (pull φ ρ).asModule where
  toAddEquiv := ρ.asModuleEquiv.toAddEquiv.trans (pull φ ρ).asModuleEquiv.symm.toAddEquiv
  map_smul' a x := by
    apply (pull φ ρ).asModuleEquiv.injective
    change ρ.asModuleEquiv (a • x) =
      (pull φ ρ).asModuleEquiv (MonoidAlgebra.mapDomainRingEquiv K φ a •
        (pull φ ρ).asModuleEquiv.symm (ρ.asModuleEquiv x))
    rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
        simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) ha hb
    | single g a =>
        rw [MonoidAlgebra.mapDomainRingEquiv_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single]
        simp [pull]

variable [FiniteDimensional K W]

theorem multiplicity_pull (φ : MulAut G) (ρ : Representation K G V)
    (τ : Representation K G W) :
    letI : IsNoetherian (MonoidAlgebra K G) τ.asModule := isNoetherian_of_tower K inferInstance
    letI : IsArtinian (MonoidAlgebra K G) τ.asModule := isArtinian_of_tower K inferInstance
    letI : IsNoetherian (MonoidAlgebra K G) (pull φ τ).asModule := isNoetherian_of_tower K inferInstance
    letI : IsArtinian (MonoidAlgebra K G) (pull φ τ).asModule := isArtinian_of_tower K inferInstance
    CompositionMultiplicity.multiplicity (R := MonoidAlgebra K G) ρ.asModule τ.asModule =
      CompositionMultiplicity.multiplicity (R := MonoidAlgebra K G)
        (pull φ ρ).asModule (pull φ τ).asModule := by
  let : IsNoetherian (MonoidAlgebra K G) τ.asModule := isNoetherian_of_tower K inferInstance
  let : IsArtinian (MonoidAlgebra K G) τ.asModule := isArtinian_of_tower K inferInstance
  let : IsNoetherian (MonoidAlgebra K G) (pull φ τ).asModule := isNoetherian_of_tower K inferInstance
  let : IsArtinian (MonoidAlgebra K G) (pull φ τ).asModule := isArtinian_of_tower K inferInstance
  exact CompositionMultiplicity.multiplicity_semilinear
    (MonoidAlgebra.mapDomainRingEquiv K φ) (pullModuleEquiv φ ρ) (pullModuleEquiv φ τ)

end Feit.SimpleRepresentationClasses
