import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! Compatibility with a fixed vector-valued map defines a subgroup of an
abstract acting group. Both actions are supplied as genuine homomorphisms;
the compatibility laws themselves are derived here. -/
namespace Feit.MatrixActionIntertwinerSubgroupR23

variable {k I G W : Type*} [CommRing k] [Fintype I] [DecidableEq I]
  [Group G] [AddCommGroup W]
  (rho : G →* (Matrix I I k)ˣ) (sigma : G →* (W ≃ₗ[ℤ] W))
  (C : W → (I → k))

def compatible : Subgroup G where
  carrier := {g | ∀ x, (rho g).val.mulVecLin (C x) = C (sigma g x)}
  one_mem' := by
    intro x
    rw [rho.map_one, sigma.map_one]
    change (1 : Matrix I I k).mulVecLin (C x) = C x
    rw [Matrix.mulVecLin_one, LinearMap.id_apply]
  mul_mem' := by
    intro g h hg hh x
    rw [rho.map_mul, sigma.map_mul]
    change ((rho g).val * (rho h).val).mulVecLin (C x) = C (sigma g (sigma h x))
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hh, hg]
  inv_mem' := by
    intro g hg x
    rw [map_inv rho, map_inv sigma]
    have hinj : Function.Injective (rho g).val.mulVecLin :=
      Matrix.mulVec_injective_of_isUnit (rho g).isUnit
    apply hinj
    change (rho g).val.mulVecLin (((rho g)⁻¹).val.mulVecLin (C x)) =
      (rho g).val.mulVecLin (C ((sigma g).symm x))
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Units.mul_inv,
      Matrix.mulVecLin_one, LinearMap.id_apply, hg, LinearEquiv.apply_symm_apply]

theorem mem_compatible_iff (g : G) :
    g ∈ compatible rho sigma C ↔ ∀ x, (rho g).val.mulVecLin (C x) = C (sigma g x) :=
  Iff.rfl

end Feit.MatrixActionIntertwinerSubgroupR23
