import Feit.WeightedUnipotentSubgroupsR2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The actual positive-weight matrix subgroups lie in the special linear group.
Determinant one is derived from nilpotence of the original matrix difference;
it is not supplied as a premise or as an abstract subgroup identification. -/

noncomputable section
namespace Feit.WeightedUnipotentSpecialLinearR2
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem det_one_add_of_isNilpotent (X : Matrix n n K) (hX : IsNilpotent X) :
    Matrix.det (1 + X) = 1 := by
  have hp : (-X).charpoly = Polynomial.X ^ Fintype.card n :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hX.neg).eq_zero
  have he := congrArg (Polynomial.eval (1 : K)) hp
  simpa only [Matrix.eval_charpoly, map_one, sub_neg_eq_add, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow] using he

theorem det_eq_one (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K w a ha) : Matrix.det (u.val : Matrix n n K) = 1 := by
  have hu := isNilpotent_of_positive_filtration w a ha
    ((u.val : Matrix n n K) - 1) u.property
  have h := det_one_add_of_isNilpotent _ hu
  have he : 1 + ((u.val : Matrix n n K) - 1) = (u.val : Matrix n n K) := by abel
  rwa [he] at h

/-- The literal matrix inclusion into SL, with determinant one proved above. -/
def toSpecialLinear (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    unitSubgroup K w a ha →* Matrix.SpecialLinearGroup n K where
  toFun u := ⟨u.val.val, det_eq_one w a ha u⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem toSpecialLinear_val (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K w a ha) :
    (toSpecialLinear w a ha u : Matrix n n K) = u.val.val := rfl

theorem toSpecialLinear_injective (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    Function.Injective (toSpecialLinear (K := K) w a ha) := by
  intro u v h
  apply Subtype.ext
  apply Units.ext
  exact congrArg (fun g : Matrix.SpecialLinearGroup n K => (g : Matrix n n K)) h

/-- The actual image subgroup in the source special linear group. -/
def specialLinearSubgroup (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    Subgroup (Matrix.SpecialLinearGroup n K) :=
  (toSpecialLinear (K := K) w a ha).range

end Feit.WeightedUnipotentSpecialLinearR2
