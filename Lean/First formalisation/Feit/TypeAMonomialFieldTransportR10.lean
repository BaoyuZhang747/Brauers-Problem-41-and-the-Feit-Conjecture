import Feit.TypeARecursiveLeviFramesR9
import Feit.TypeAMonomialTorusChartsR9
import Feit.TypeAProjectiveDiagonalEmbeddingR8
import Feit.WeightCentralizerActionPowersR7

/-! WORK ONLY. The actual field-point semilinear automorphism and its inverse
carry literal monomial matrices to monomial matrices. The diagonal tuple is
retained explicitly, and the permutation is conjugated in its actual order.
Only field automorphisms are inverted; no test-algebra inverse is used. -/
noncomputable section
namespace Feit.TypeAMonomialFieldTransportR10
open Matrix MatrixPermutationConjugationR3 ClassicalConcreteTorusBaseChangeR8
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerActionPowersR7
open StandardUnitaryMatrixActionsR7 TypeAProjectiveDiagonalEmbeddingR8
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (e : Equiv.Perm I) (b : Bool) (sigma : L≃+*L)

theorem ambient_diagonal (d : I→Lˣ) :
    ambient I L e b sigma (diagonalUnit L I d)=
      diagonalUnit L I (tupleAction I L e (ScalarLabelOptionalFieldR7.unitAction L b sigma) d) := by
  rw [TypeARecursiveLeviFramesR9.ambient_eq_frobenius,
    TypeAMonomialTorusChartsR9.frobenius_diagonal]
  cases b <;> rfl

theorem ambient_permutation (t : Equiv.Perm I) :
    ambient I L e b sigma (permutationUnit L t)=
      permutationUnit L (e*t*e⁻¹) := by
  rw [TypeARecursiveLeviFramesR9.ambient_eq_frobenius]
  change permutationUnit L e*
    MatrixSemilinearBaseChangeR8.word I L sigma.toRingHom b (permutationUnit L t)*
      (permutationUnit L e)⁻¹=_
  rw [MatrixSemilinearBaseChangeR8.word_field,matrixAction_permutation]
  simp only [permutationUnit,map_mul,map_inv]

theorem ambient_monomial (d : I→Lˣ) (t : Equiv.Perm I) :
    ambient I L e b sigma (diagonalUnit L I d*permutationUnit L t)=
      diagonalUnit L I (tupleAction I L e (ScalarLabelOptionalFieldR7.unitAction L b sigma) d)*
        permutationUnit L (e*t*e⁻¹) := by
  rw [map_mul,ambient_diagonal,ambient_permutation]

theorem inverse_monomial (d : I→Lˣ) (t : Equiv.Perm I) :
    (ambient I L e b sigma).symm (diagonalUnit L I d*permutationUnit L t)=
      diagonalUnit L I
        ((tupleAction I L e (ScalarLabelOptionalFieldR7.unitAction L b sigma)).symm d)*
          permutationUnit L (e⁻¹*t*e) := by
  apply (ambient I L e b sigma).injective
  rw [MulEquiv.apply_symm_apply,ambient_monomial,MulEquiv.apply_symm_apply]
  have hp : e*(e⁻¹*t*e)*e⁻¹=t := by group
  rw [hp]

theorem inverse_power_monomial (m : ℕ) (d : I→Lˣ) (t : Equiv.Perm I) :
    ((ambient I L e b sigma)^m).symm (diagonalUnit L I d*permutationUnit L t)=
      diagonalUnit L I
        ((tupleAction I L (e^m)
          (ScalarLabelOptionalFieldR7.unitAction L (powerGraph b m) (sigma^m))).symm d)*
            permutationUnit L ((e^m)⁻¹*t*(e^m)) := by
  rw [ambient_power]
  exact inverse_monomial I L (e^m) (powerGraph b m) (sigma^m) d t

end Feit.TypeAMonomialFieldTransportR10
