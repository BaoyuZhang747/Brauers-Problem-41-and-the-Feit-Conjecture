import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Group.Units.Equiv

/-! Same-index matrix reindexing is inner conjugation by the actual permutation
unit. The unit is obtained from Mathlib's permutation-matrix homomorphism, so
its inverse and multiplication laws are derived from that existing map. This
is a coordinate helper, with no character or Hermitian-form transport premise. -/

noncomputable section
namespace Feit.MatrixPermutationConjugationR3

variable (R : Type*) {n : Type*} [Fintype n] [DecidableEq n]

section Semiring
variable [Semiring R]

/-- The permutation unit with row convention `P i j = 1` iff `e.symm i = j`. -/
def permutationUnit (e : Equiv.Perm n) : (Matrix n n R)ˣ :=
  (Matrix.permMatrixHom (R := R) (n := n)).toHomUnits e

@[simp] theorem permutationUnit_val (e : Equiv.Perm n) :
    (permutationUnit R e).val = Equiv.Perm.permMatrix R e.symm := rfl

@[simp] theorem permutationUnit_inv_val (e : Equiv.Perm n) :
    ((permutationUnit R e)⁻¹).val = e.permMatrix R := by
  change (e⁻¹)⁻¹.permMatrix R = _
  rw [inv_inv]

theorem permutationUnit_apply (e : Equiv.Perm n) (i j : n) :
    (permutationUnit R e).val i j = if e.symm i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem permutationUnit_inv_apply (e : Equiv.Perm n) (i j : n) :
    ((permutationUnit R e)⁻¹).val i j = if e i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem permutationUnit_val_eq_reindex_one (e : Equiv.Perm n) :
    (permutationUnit R e).val = Matrix.reindex e (Equiv.refl n) (1 : Matrix n n R) := by
  calc
    (permutationUnit R e).val = e.symm.toPEquiv.toMatrix * (1 : Matrix n n R) := by
      rw [Matrix.mul_one]
      rfl
    _ = (1 : Matrix n n R).submatrix e.symm id := PEquiv.toMatrix_toPEquiv_mul _ _
    _ = _ := rfl

theorem permutationUnit_inv_val_eq_reindex_one (e : Equiv.Perm n) :
    ((permutationUnit R e)⁻¹).val = Matrix.reindex (Equiv.refl n) e (1 : Matrix n n R) := by
  rw [permutationUnit_inv_val]
  calc
    e.permMatrix R = (1 : Matrix n n R) * e.toPEquiv.toMatrix := by
      rw [Matrix.one_mul]
    _ = (1 : Matrix n n R).submatrix id e.symm := PEquiv.mul_toMatrix_toPEquiv _ _
    _ = _ := rfl

/-- Literal reindexing is conjugation by this actual matrix unit. -/
theorem reindex_eq_conjugation (e : Equiv.Perm n) (X : Matrix n n R) :
    Matrix.reindex e e X =
      (permutationUnit R e).val * X * ((permutationUnit R e)⁻¹).val := by
  rw [permutationUnit_val, permutationUnit_inv_val]
  change Matrix.reindex e e X = e.symm.toPEquiv.toMatrix * X * e.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- The same identity for the genuine unit-group reindex equivalence. -/
theorem reindex_units_eq_conjugation (e : Equiv.Perm n) (u : (Matrix n n R)ˣ) :
    Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv u =
      permutationUnit R e * u * (permutationUnit R e)⁻¹ := by
  apply Units.ext
  exact reindex_eq_conjugation R e u.val

end Semiring

section CommRing
variable [CommRing R]

theorem det_permutationUnit (e : Equiv.Perm n) :
    (permutationUnit R e).val.det = (Equiv.Perm.sign e : R) := by
  rw [permutationUnit_val, Matrix.det_permutation, Equiv.Perm.sign_symm]

end CommRing
end Feit.MatrixPermutationConjugationR3
