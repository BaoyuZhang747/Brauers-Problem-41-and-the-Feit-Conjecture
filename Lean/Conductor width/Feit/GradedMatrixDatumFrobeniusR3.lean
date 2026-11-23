import Feit.GradedMatrixDatumActionR3
import Feit.MatrixGraphFrobeniusR3

/-! Coefficient automorphisms on the actual graded-matrix datum, with the
literal compatibility for simultaneous conjugation. The coefficient map may
have arbitrary order, as does Frobenius on an algebraic closure. -/

namespace Feit.GradedMatrixDatumFrobeniusR3
open GradedMatrixDatumActionR3

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

def coefficients (σ : K ≃+* K) : Datum K n ≃ Datum K n where
  toFun d := ⟨fun a => (d.projectors a).map σ, d.operator.map σ⟩
  invFun d := ⟨fun a => (d.projectors a).map σ.symm, d.operator.map σ.symm⟩
  left_inv d := by
    apply Datum.ext
    · funext a; ext i j; exact σ.symm_apply_apply _
    · ext i j; exact σ.symm_apply_apply _
  right_inv d := by
    apply Datum.ext
    · funext a; ext i j; exact σ.apply_symm_apply _
    · ext i j; exact σ.apply_symm_apply _

@[simp] theorem coefficients_projectors (σ : K ≃+* K) (d : Datum K n) (a : ℤ) :
    (coefficients σ d).projectors a = (d.projectors a).map σ := rfl

@[simp] theorem coefficients_operator (σ : K ≃+* K) (d : Datum K n) :
    (coefficients σ d).operator = d.operator.map σ := rfl

theorem coefficients_smul (σ : K ≃+* K) (u : (Matrix n n K)ˣ) (d : Datum K n) :
    coefficients σ (u • d) = MatrixGraphFrobeniusR3.coefficients σ u • coefficients σ d := by
  apply Datum.ext
  · funext a
    change (u.val * d.projectors a * u.inv).map σ =
      u.val.map σ * (d.projectors a).map σ * u.inv.map σ
    exact map_mul σ.mapMatrix _ _ |>.trans (congrArg (· * u.inv.map σ) (map_mul σ.mapMatrix _ _))
  · change (u.val * d.operator * u.inv).map σ =
      u.val.map σ * d.operator.map σ * u.inv.map σ
    exact map_mul σ.mapMatrix _ _ |>.trans (congrArg (· * u.inv.map σ) (map_mul σ.mapMatrix _ _))

theorem coefficients_weightProjector (σ : K ≃+* K) (w : n → ℤ) (a : ℤ) :
    (weightProjector K n w a).map σ = weightProjector K n w a := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.map_apply, weightProjector, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [weightProjector, Matrix.diagonal_apply_ne _ hij, hij]

end Feit.GradedMatrixDatumFrobeniusR3
