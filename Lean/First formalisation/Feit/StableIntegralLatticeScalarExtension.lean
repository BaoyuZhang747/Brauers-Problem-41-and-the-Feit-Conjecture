import Feit.StableIntegralLattice
import Mathlib.LinearAlgebra.Span.TensorProduct

/-! A stable spanning lattice recovers its actual characteristic-zero
representation after extension to the fraction field. No lattice-independence
or decomposition-character input is involved. -/

noncomputable section
namespace Feit.StableIntegralLattice

open scoped TensorProduct

variable {O F G V : Type*} [CommRing O] [CommRing F] [Algebra O F]
  [Algebra.IsEpi O F] [Module.Flat O F]
  [Group G] [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  {ρ : Representation F G V} (L : StableIntegralLattice O ρ)

/-- The actual map a tensor v maps to a times v is an isomorphism. -/
def scalarExtensionLinearEquiv : F ⊗[O] L.toSubrepresentation.toSubmodule ≃ₗ[F] V :=
  (L.toSubrepresentation.toSubmodule.tensorEquivSpan F).trans
    ((LinearEquiv.ofEq _ _ L.span_eq_top).trans Submodule.topEquiv)

@[simp] theorem scalarExtensionLinearEquiv_tmul (a : F)
    (v : L.toSubrepresentation.toSubmodule) :
    L.scalarExtensionLinearEquiv (a ⊗ₜ[O] v) = a • (v : V) := rfl

/-- The scalar-extension isomorphism intertwines every actual group operator. -/
def scalarExtensionEquiv :
    Representation.Equiv (IntegralReduction.baseChange (k := F) L.integralRepresentation) ρ where
  __ := L.scalarExtensionLinearEquiv
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul a v =>
      change L.scalarExtensionLinearEquiv
        (a ⊗ₜ[O] L.integralRepresentation g v) = ρ g
          (L.scalarExtensionLinearEquiv (a ⊗ₜ[O] v))
      simp only [scalarExtensionLinearEquiv_tmul, integralRepresentation_apply,
        LinearMap.map_smul]

@[simp] theorem scalarExtensionEquiv_tmul (a : F)
    (v : L.toSubrepresentation.toSubmodule) :
    L.scalarExtensionEquiv (a ⊗ₜ[O] v) = a • (v : V) := rfl

end Feit.StableIntegralLattice
