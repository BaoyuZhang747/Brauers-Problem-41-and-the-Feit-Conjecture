import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.FinCases

/-! Exact integer certificates for an E8 Cartan basis in the A4 pair glue.
The canonical coordinates append a zero fifth coordinate in each factor.
The quotient-lattice attachment is a separate theorem: this file checks the
explicit matrices and their inverse, without assuming a lattice identification. -/
namespace Feit.TypeA4PairCartanCertificateR20
open scoped BigOperators

def canonicalRows : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -2, 0, 0, 0, 0;
     -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, 0, 0, 0, 0;
     0, -1, 1, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, -1, 1;
     0, 0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 0, -1, 1, 0, 0]

def glueBasisRows : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 2;
     0, 1, 0, 0, 0, 0, 0, 2;
     0, 0, 1, 0, 0, 0, 0, 2;
     0, 0, 0, 1, 0, 0, 0, 2;
     0, 0, 0, 0, 1, 0, 0, -1;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 5]

def basisRows : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -2, 0, 0, 0, 2;
     -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, 0, 0, 0, 0;
     0, -1, 1, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, -1, 1, 0;
     0, 0, 0, 0, -1, 1, 0, 0]

def inverseRows : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -2, -2, -3, -2, 0, 0, 0;
     -1, -1, -2, -3, -2, 0, 0, 0;
     -1, -1, -2, -2, -2, 0, 0, 0;
     -1, -1, -1, -2, -2, 0, 0, 0;
     0, 0, 0, 0, 0, -1, -1, -1;
     0, 0, 0, 0, 0, -1, -1, 0;
     0, 0, 0, 0, 0, -1, 0, 0;
     -2, -3, -4, -6, -5, 0, 0, 0]

/-- Five times the centered-coordinate form, in the canonical eight coordinates. -/
def scaledMetric (i j : Fin 8) : ℤ :=
  if (i.val < 4 ↔ j.val < 4) then (if i = j then 4 else -1) else 0

theorem basis_mul_inverse (i j : Fin 8) :
    (∑ k, basisRows i k * inverseRows k j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem inverse_mul_basis (i j : Fin 8) :
    (∑ k, inverseRows i k * basisRows k j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem basis_mul_glue (i j : Fin 8) :
    (∑ k, basisRows i k * glueBasisRows k j) = canonicalRows i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem canonical_gram (i j : Fin 8) :
    (∑ a, ∑ b, canonicalRows i a * scaledMetric a b * canonicalRows j b) =
      5 * CartanMatrix.E₈ i j := by
  fin_cases i <;> fin_cases j <;> decide

end Feit.TypeA4PairCartanCertificateR20
