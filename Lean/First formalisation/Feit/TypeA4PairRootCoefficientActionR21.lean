import Feit.TypeA4PairRootParametersR21
import Feit.MatrixGraphFrobeniusR3

/-! Coefficient automorphisms act on the actual simple-root parameter units.
The two defining matrices are mapped from integers, hence are fixed entrywise.
The same root unit at t is consequently sent to the same root unit at sigma(t),
including its literal negative-parameter inverse. No pinning or field action
on an independently supplied finite group is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootCoefficientActionR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem matrixMap_coefficients (σ : k ≃+* k) (M : IntegralMatrix) :
    (matrixMap k M).map σ = matrixMap k M := by
  ext a b
  change σ ((M a b : ℤ) : k) = ((M a b : ℤ) : k)
  exact map_intCast σ (M a b)

theorem raisingK_coefficients (σ : k ≃+* k) (i : Fin 8) :
    (raisingK k i).map σ = raisingK k i :=
  matrixMap_coefficients k σ (raising i)

theorem dividedSquareK_coefficients (σ : k ≃+* k) (i : Fin 8) :
    (dividedSquareK k i).map σ = dividedSquareK k i :=
  matrixMap_coefficients k σ (dividedSquare i)

theorem coefficients_rootHom (σ : k ≃+* k) (i : Fin 8) (t : k) :
    coefficients σ (rootHom k i (Multiplicative.ofAdd t)) =
      rootHom k i (Multiplicative.ofAdd (σ t)) := by
  apply Units.ext
  rw [coefficients_val, rootHom_val, rootHom_val]
  change σ.mapMatrix (1 + t • raisingK k i + t ^ 2 • dividedSquareK k i) = _
  rw [map_add, map_add, map_one]
  change 1 + (t • raisingK k i).map σ + (t ^ 2 • dividedSquareK k i).map σ = _
  rw [Matrix.map_smul' σ t (raisingK k i) (map_mul σ),
    Matrix.map_smul' σ (t ^ 2) (dividedSquareK k i) (map_mul σ),
    raisingK_coefficients, dividedSquareK_coefficients, map_pow]

theorem coefficients_rootHom_inv (σ : k ≃+* k) (i : Fin 8) (t : k) :
    (coefficients σ (rootHom k i (Multiplicative.ofAdd t))).inv =
      1 + (-(σ t)) • raisingK k i + (-(σ t)) ^ 2 • dividedSquareK k i := by
  rw [coefficients_rootHom, rootHom_inv]

theorem coefficients_rootHom_fixed_iff (σ : k ≃+* k) (i : Fin 8) (t : k) :
    coefficients σ (rootHom k i (Multiplicative.ofAdd t)) =
      rootHom k i (Multiplicative.ofAdd t) ↔ σ t = t := by
  rw [coefficients_rootHom]
  constructor
  · intro h
    have he := rootHom_injective k i h
    exact congrArg Multiplicative.toAdd he
  · intro h
    rw [h]

end Feit.TypeA4PairRootCoefficientActionR21
