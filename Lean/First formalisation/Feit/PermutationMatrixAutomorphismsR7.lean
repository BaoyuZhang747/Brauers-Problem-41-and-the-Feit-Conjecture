import Feit.MatrixPermutationConjugationR3
import Feit.MatrixGraphFrobeniusR3

/-! Literal permutation units are fixed by coefficient automorphisms and
inverse transpose. Commuting index permutations give commuting actual
units; reindexing retains these exact properties. -/

noncomputable section
open scoped Classical
namespace Feit.PermutationMatrixAutomorphismsR7
open Matrix MatrixPermutationConjugationR3 MatrixGraphFrobeniusR3

variable (L : Type*) [Field L] {I J : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem coefficients_permutation (sigma : L≃+*L) (p : Equiv.Perm I) :
    coefficients sigma (permutationUnit L p)=permutationUnit L p := by
  apply Units.ext
  ext i j
  change sigma ((permutationUnit L p).val i j)=(permutationUnit L p).val i j
  rw [permutationUnit_apply]
  split_ifs <;> simp

theorem inverseTranspose_permutation (p : Equiv.Perm I) :
    inverseTranspose (permutationUnit L p)=permutationUnit L p := by
  apply Units.ext
  ext i j
  change ((permutationUnit L p)⁻¹).val j i=(permutationUnit L p).val i j
  rw [permutationUnit_inv_apply,permutationUnit_apply]
  simp only [eq_comm,Equiv.eq_symm_apply]

theorem permutation_commute (p q : Equiv.Perm I) (hpq : Commute p q) :
    Commute (permutationUnit L p) (permutationUnit L q) :=
  hpq.map (Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits

theorem reindex_coefficients (e : I≃J) (sigma : L≃+*L) (g:GeneralLinearGroup I L) :
    coefficients sigma (Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv g)=
      Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv (coefficients sigma g) := by
  apply Units.ext
  rfl

theorem reindex_inverseTranspose (e : I≃J) (g:GeneralLinearGroup I L) :
    inverseTranspose (Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv g)=
      Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv (inverseTranspose g) := by
  apply Units.ext
  rfl

end Feit.PermutationMatrixAutomorphismsR7
