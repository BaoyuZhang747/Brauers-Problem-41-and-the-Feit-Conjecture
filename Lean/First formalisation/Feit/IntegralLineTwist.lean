import Feit.StableIntegralLattice

/-! Actual unit-valued line twists commute with integral reduction. The same
finite spanning lattice carries the fraction-field twist, and the residue
operators are literally twisted by the reduced line. No invariance of a
composition coefficient or decomposition number is an assumption. -/

noncomputable section
namespace Feit.IntegralReduction

open scoped TensorProduct

variable {O k G M : Type*} [CommRing O] [CommRing k] [Algebra O k]
  [Group G] [AddCommGroup M] [Module O M]

/-- Scalar twisting over a commutative integral coefficient ring. -/
def unitTwist (ℓ : G →* Oˣ) (ρ : Representation O G M) : Representation O G M where
  toFun g := (ℓ g : O) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [Module.End.mul_apply, smul_smul, mul_comm]

def mapUnitLine (ℓ : G →* Oˣ) : G →* kˣ :=
  (Units.map (algebraMap O k).toMonoidHom).comp ℓ

@[simp] theorem mapUnitLine_apply (ℓ : G →* Oˣ) (g : G) :
    ((mapUnitLine (k := k) ℓ) g : k) = algebraMap O k (ℓ g : O) := rfl

/-- Tensor reduction commutes with the actual line twist. -/
theorem baseChange_unitTwist (ℓ : G →* Oˣ) (ρ : Representation O G M) :
    baseChange (k := k) (unitTwist ℓ ρ) =
      unitTwist (mapUnitLine ℓ) (baseChange (k := k) ρ) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
      change a ⊗ₜ[O] ((ℓ g : O) • ρ g m) =
        algebraMap O k (ℓ g : O) • (a ⊗ₜ[O] ρ g m)
      rw [TensorProduct.tmul_smul]
      exact (IsScalarTower.algebraMap_smul k (ℓ g : O) (a ⊗ₜ[O] ρ g m)).symm
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end Feit.IntegralReduction

namespace Feit.StableIntegralLattice

open scoped TensorProduct

variable {O F k G V : Type*} [CommRing O] [Field F] [CommRing k]
  [Algebra O F] [Algebra O k] [Group G] [AddCommGroup V]
  [Module O V] [Module F V] [IsScalarTower O F V]
  {ρ : Representation F G V}

/-- A unit-valued integral line preserves the same actual lattice. -/
def unitTwist (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ) :
    StableIntegralLattice O
      (IntegralReduction.unitTwist (IntegralReduction.mapUnitLine ℓ) ρ) where
  toSubrepresentation :=
    { toSubmodule := L.toSubrepresentation.toSubmodule
      apply_mem_toSubmodule := by
        intro g v hv
        change algebraMap O F (ℓ g : O) • ρ g v ∈ L.toSubrepresentation.toSubmodule
        rw [IsScalarTower.algebraMap_smul]
        exact L.toSubrepresentation.toSubmodule.smul_mem (ℓ g : O)
          (L.toSubrepresentation.apply_mem_toSubmodule g hv) }
  fg := L.fg
  span_eq_top := L.span_eq_top

theorem integralRepresentation_unitTwist (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ) :
    (L.unitTwist ℓ).integralRepresentation =
      IntegralReduction.unitTwist ℓ L.integralRepresentation := by
  ext g v
  exact IsScalarTower.algebraMap_smul F (ℓ g : O) (ρ g v.val)

/-- Reduction of the twisted ambient representation has the explicitly reduced line. -/
theorem reduction_unitTwist (L : StableIntegralLattice O ρ) (ℓ : G →* Oˣ) :
    (L.unitTwist ℓ).reduction k =
      IntegralReduction.unitTwist (IntegralReduction.mapUnitLine ℓ) (L.reduction k) := by
  exact (congrArg
    (fun r : Representation O G L.toSubrepresentation.toSubmodule =>
      IntegralReduction.baseChange (k := k) r)
    (integralRepresentation_unitTwist L ℓ)).trans
      (IntegralReduction.baseChange_unitTwist ℓ L.integralRepresentation)

end Feit.StableIntegralLattice
