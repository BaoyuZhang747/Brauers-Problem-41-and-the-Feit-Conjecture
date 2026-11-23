import Feit.IntegerWeightCocharacterLaurentR3
import Feit.WeightedZeroGradeUnitsR3

/-! Exact centralizer equations of the universal Laurent diagonal matrix.
Unlike a centralizer tested only on finite-field points, these equations
distinguish every pair of integer weights in every characteristic. This is
still a literal matrix-group statement, not an algebraic Levi assertion. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.IntegerWeightLaurentCentralizerR6
open Matrix IntegerWeightCocharacterLaurentR3
open MatrixWeightTracePairingR2 WeightedZeroGradeUnitsR3

variable (K : Type*) [Field K] {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℤ)

def constantUnits : (Matrix I I K)ˣ →* (Matrix I I (LaurentPolynomial K))ˣ :=
  Units.map ((LaurentPolynomial.C : K →+* LaurentPolynomial K).mapMatrix).toMonoidHom

theorem matrix_commutes_iff (A : Matrix I I K) :
    A.map LaurentPolynomial.C * (coordinates K w).val=
      (coordinates K w).val * A.map LaurentPolynomial.C ↔ A∈grade K w 0 := by
  constructor
  · intro h i j hij
    by_contra hn
    have he := congrArg (fun B : Matrix I I (LaurentPolynomial K) => B i j) h
    simp only [coordinates_matrix,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.map_apply,LaurentPolynomial.T_mul] at he
    have hd := congrArg LaurentPolynomial.degree he
    simp only [LaurentPolynomial.degree_C_mul_T _ _ hn,WithBot.coe_inj] at hd
    exact hij (by omega)
  · intro h
    ext i j
    simp only [coordinates_matrix,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.map_apply,LaurentPolynomial.T_mul]
    by_cases hw : w i=w j
    · rw [hw]
    · rw [h i j (sub_ne_zero.mpr hw),map_zero,zero_mul,zero_mul]

theorem units_commutes_iff (g : (Matrix I I K)ˣ) :
    constantUnits K g * coordinates K w=coordinates K w * constantUnits K g ↔
      g∈degreeZeroUnits w K := by
  rw [Units.ext_iff]
  exact matrix_commutes_iff K w g.val

theorem centralizer_comap :
    (Subgroup.centralizer ({coordinates K w}:Set (Matrix I I (LaurentPolynomial K))ˣ)).comap
      (constantUnits K)=degreeZeroUnits w K := by
  ext g
  change (∀ h∈({coordinates K w}:Set (Matrix I I (LaurentPolynomial K))ˣ),
    h*constantUnits K g=constantUnits K g*h) ↔ _
  simp only [Set.mem_singleton_iff,forall_eq]
  rw [eq_comm,units_commutes_iff]

theorem block_range_eq_centralizer_comap :
    (blockUnitEmbedding w K).range=
      (Subgroup.centralizer ({coordinates K w}:Set (Matrix I I (LaurentPolynomial K))ˣ)).comap
        (constantUnits K) := by
  rw [range_blockUnitEmbedding,centralizer_comap]

end Feit.IntegerWeightLaurentCentralizerR6
