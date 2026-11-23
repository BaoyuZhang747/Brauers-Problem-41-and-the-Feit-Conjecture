import Feit.IntegralRepresentationScalarExtension

/-!
# Actual finite-dimensional intertwining spaces and field extension

The existing finite matrix-equation equivalence is transported through actual
bases. The result concerns the literal tensor extension of the given
representations; no realization or commuting-base-change hypothesis is used.
-/

noncomputable section

open scoped TensorProduct
open Representation

namespace Feit.RepresentationHomBaseChangeR2

section Transport

variable {k G V W V' W' : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  {ρ : Representation k G V} {σ : Representation k G W}
  {ρ' : Representation k G V'} {σ' : Representation k G W'}

/-- Actual conjugation of intertwiners through two representation equivalences. -/
def homCongr (e : Representation.Equiv ρ ρ') (f : Representation.Equiv σ σ') :
    IntertwiningMap ρ σ ≃ₗ[k] IntertwiningMap ρ' σ' where
  toFun t := f.toIntertwiningMap.comp (t.comp e.symm.toIntertwiningMap)
  invFun t := f.symm.toIntertwiningMap.comp (t.comp e.toIntertwiningMap)
  left_inv t := by ext v; simp
  right_inv t := by ext v; simp
  map_add' s t := by ext v; simp
  map_smul' a t := by ext v; simp

@[simp] theorem homCongr_apply (e : Representation.Equiv ρ ρ')
    (f : Representation.Equiv σ σ') (t : IntertwiningMap ρ σ) (v : V') :
    homCongr e f t v = f (t (e.symm v)) := rfl

end Transport

section Coordinates

variable {k G V : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The actual given representation in the coordinates of a chosen basis. -/
def coordinates (ρ : Representation k G V) :
    Representation k G (Fin (Module.finrank k V) → k) :=
  ((Module.finBasis k V).equivFun.conjAlgEquiv k).toMonoidHom.comp ρ

def coordinateEquiv (ρ : Representation k G V) :
    Representation.Equiv ρ (coordinates ρ) :=
  .mk (Module.finBasis k V).equivFun (fun g => by
    ext v
    simp [coordinates, LinearEquiv.conjAlgEquiv_apply])

variable (K : Type*) [Field K] [Algebra k K]

/-- Tensor extension and entrywise extension of these actual coordinates agree. -/
def baseChangeCoordinateEquiv (ρ : Representation k G V) :
    Representation.Equiv (IntegralReduction.baseChange (k := K) ρ)
      (coordinateScalarExtension (algebraMap k K) (coordinates ρ)) :=
  (IntegralReduction.baseChangeEquiv (coordinateEquiv ρ)).trans
    (IntegralReduction.coordinateBaseChangeEquiv (coordinates ρ))

end Coordinates

section BaseChange

variable {k G V W : Type*} [Field k] [Monoid G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (K : Type*) [Field K] [Algebra k K]

/-- The finite-dimensional Hom space commutes with genuine tensor base change.
The middle equivalence solves the actual finite intertwining equations. -/
def homBaseChangeEquiv (ρ : Representation k G V) (σ : Representation k G W) :
    K ⊗[k] IntertwiningMap ρ σ ≃ₗ[K]
      IntertwiningMap (IntegralReduction.baseChange (k := K) ρ)
        (IntegralReduction.baseChange (k := K) σ) := by
  letI : Fintype G := Fintype.ofFinite G
  exact ((homCongr (coordinateEquiv ρ) (coordinateEquiv σ)).baseChange k K _ _).trans
    ((intertwiningMapScalarExtensionEquiv (L := K) (coordinates ρ) (coordinates σ)).trans
      (homCongr (baseChangeCoordinateEquiv K ρ) (baseChangeCoordinateEquiv K σ)).symm)

/-- In particular, extension of the coefficient field preserves the dimension
of the genuine equivariant Hom space. -/
theorem finrank_hom_baseChange (ρ : Representation k G V) (σ : Representation k G W) :
    Module.finrank K
        (IntertwiningMap (IntegralReduction.baseChange (k := K) ρ)
          (IntegralReduction.baseChange (k := K) σ)) =
      Module.finrank k (IntertwiningMap ρ σ) := by
  rw [← (homBaseChangeEquiv K ρ σ).finrank_eq, Module.finrank_baseChange]

end BaseChange

end Feit.RepresentationHomBaseChangeR2
