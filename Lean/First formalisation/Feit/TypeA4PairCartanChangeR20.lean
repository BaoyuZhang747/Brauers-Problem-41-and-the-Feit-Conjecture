import Feit.TypeA4PairCartanCertificateR20
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The explicit integral change from E8 simple-root coefficients to the
prescribed glue-basis coefficients. The actual lattice attachment is separate. -/
namespace Feit.TypeA4PairCartanChangeR20
open scoped BigOperators
open TypeA4PairCartanCertificateR20

theorem basis_inverse : basisRows * inverseRows = 1 := by
  ext i j
  exact basis_mul_inverse i j

theorem inverse_basis : inverseRows * basisRows = 1 := by
  ext i j
  exact inverse_mul_basis i j

/-- Right multiplication by the already checked integral basis matrix. -/
def coordinateChange : (Fin 8 → ℤ) ≃ₗ[ℤ] (Fin 8 → ℤ) :=
  Matrix.toLinearEquivRight'OfInv inverse_basis basis_inverse

theorem coordinateChange_apply (a : Fin 8 → ℤ) (j : Fin 8) :
    coordinateChange a j = ∑ i, a i * basisRows i j := rfl

theorem coordinateChange_symm_apply (a : Fin 8 → ℤ) (j : Fin 8) :
    coordinateChange.symm a j = ∑ i, a i * inverseRows i j := rfl

theorem coordinateChange_single (i : Fin 8) :
    coordinateChange (Pi.single i 1) = basisRows i := by
  funext j
  rw [coordinateChange_apply]
  simp [Pi.single_apply]

end Feit.TypeA4PairCartanChangeR20
