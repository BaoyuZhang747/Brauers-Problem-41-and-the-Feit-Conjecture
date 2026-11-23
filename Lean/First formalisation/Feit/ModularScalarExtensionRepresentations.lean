import Feit.ModularScalarExtensionClasses
import Feit.IntegralReductionTower

/-! The exact scalar-extension coefficient formula is identified with the
literal tensor base change of representations, including its actual
group-algebra module. -/

noncomputable section
namespace Feit.ModularScalarExtension

open CompositionMultiplicity SimpleRepresentationClasses

universe u
variable {k E G V W : Type u} [Field k] [Field E] [Algebra k E] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def asModuleRepresentationEquiv (ρ : Representation k G V) :
    Representation.Equiv
      (GroupAlgebraRepresentation.representation (K := k) (G := G) (M := ρ.asModule)) ρ where
  __ := ρ.asModuleEquiv
  isIntertwining' g := by
    ext v
    change ρ.asModuleEquiv ((MonoidAlgebra.single g (1 : k)) • v) = ρ g (ρ.asModuleEquiv v)
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]

def baseChangedModuleEquiv (ρ : Representation k G V) :
    Extended (k := k) (G := G) (M := ρ.asModule) E ≃ₗ[MonoidAlgebra E G]
      (IntegralReduction.baseChange (k := E) ρ).asModule :=
  moduleEquivOfEquiv (IntegralReduction.baseChangeEquiv (asModuleRepresentationEquiv ρ))

local instance [FiniteDimensional k V] (ρ : Representation k G V) :
    IsNoetherian (MonoidAlgebra k G) ρ.asModule :=
  isNoetherian_of_tower k (ρ.asModuleEquiv.isNoetherian_iff.mpr inferInstance)
local instance [FiniteDimensional k V] (ρ : Representation k G V) :
    IsArtinian (MonoidAlgebra k G) ρ.asModule :=
  isArtinian_of_tower k (ρ.asModuleEquiv.isArtinian_iff.mpr inferInstance)
local instance [FiniteDimensional k V] (ρ : Representation k G V) :
    IsNoetherian (MonoidAlgebra E G) (IntegralReduction.baseChange (k := E) ρ).asModule :=
  isNoetherian_of_tower E
    ((IntegralReduction.baseChange (k := E) ρ).asModuleEquiv.isNoetherian_iff.mpr inferInstance)
local instance [FiniteDimensional k V] (ρ : Representation k G V) :
    IsArtinian (MonoidAlgebra E G) (IntegralReduction.baseChange (k := E) ρ).asModule :=
  isArtinian_of_tower E
    ((IntegralReduction.baseChange (k := E) ρ).asModuleEquiv.isArtinian_iff.mpr inferInstance)

variable (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra E G) T]

theorem coefficient_eq_representationMultiplicity [FiniteDimensional k V]
    (ρ : Representation k G V) :
    coefficient (k := k) (E := E) (G := G) T ρ.asModule =
      multiplicity (R := MonoidAlgebra E G) T (IntegralReduction.baseChange (k := E) ρ).asModule :=
  multiplicity_equiv T (baseChangedModuleEquiv (E := E) ρ)

/-- The whole original coefficient list controls every coefficient of the
actual scalar-extended representation. No original simple factor is required
to stay simple over the extended coefficient field. -/
theorem multiplicity_baseChange_eq_of_classes [Finite G]
    [FiniteDimensional k V] [FiniteDimensional k W]
    (ρ : Representation k G V) (τ : Representation k G W)
    (h : ∀ c : Class k G, multiplicity (R := MonoidAlgebra k G) (Carrier k G c) ρ.asModule =
      multiplicity (R := MonoidAlgebra k G) (Carrier k G c) τ.asModule) :
    multiplicity (R := MonoidAlgebra E G) T (IntegralReduction.baseChange (k := E) ρ).asModule =
      multiplicity (R := MonoidAlgebra E G) T (IntegralReduction.baseChange (k := E) τ).asModule := by
  rw [← coefficient_eq_representationMultiplicity T ρ, ← coefficient_eq_representationMultiplicity T τ]
  exact coefficient_eq_of_classes T h

end Feit.ModularScalarExtension
