import Feit.WeightedUnipotentSpecialLinearR2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Conjugation by actual invertible matrices as genuine automorphisms
of SL. The inclusion and composition identities retain literal matrices. -/

namespace Feit.LinearMatrixConjugationR3

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

def specialLinear (g : (Matrix n n K)ˣ) : MulAut (Matrix.SpecialLinearGroup n K) where
  toFun u := ⟨g.val * (u : Matrix n n K) * g.inv,
    (Matrix.det_units_conj g (u : Matrix n n K)).trans u.property⟩
  invFun u := ⟨g.inv * (u : Matrix n n K) * g.val,
    (Matrix.det_units_conj g⁻¹ (u : Matrix n n K)).trans u.property⟩
  left_inv u := by
    apply Subtype.ext
    change g.inv * (g.val * (u : Matrix n n K) * g.inv) * g.val = (u : Matrix n n K)
    simp only [← mul_assoc, g.inv_val, one_mul]
    rw [mul_assoc, g.inv_val, mul_one]
  right_inv u := by
    apply Subtype.ext
    change g.val * (g.inv * (u : Matrix n n K) * g.val) * g.inv = (u : Matrix n n K)
    simp only [← mul_assoc, g.val_inv, one_mul]
    rw [mul_assoc, g.val_inv, mul_one]
  map_mul' u v := by
    apply Subtype.ext
    change g.val * ((u : Matrix n n K) * (v : Matrix n n K)) * g.inv =
      (g.val * (u : Matrix n n K) * g.inv) * (g.val * (v : Matrix n n K) * g.inv)
    simp only [mul_assoc, ← mul_assoc g.inv g.val, g.inv_val, one_mul]

@[simp] theorem specialLinear_val (g : (Matrix n n K)ˣ) (u : Matrix.SpecialLinearGroup n K) :
    (specialLinear g u : Matrix n n K) = g.val * (u : Matrix n n K) * g.inv := rfl

theorem specialLinear_mul (g h : (Matrix n n K)ˣ) (u : Matrix.SpecialLinearGroup n K) :
    specialLinear (g * h) u = specialLinear g (specialLinear h u) := by
  apply Subtype.ext
  change (g.val * h.val) * (u : Matrix n n K) * (h.inv * g.inv) =
    g.val * (h.val * (u : Matrix n n K) * h.inv) * g.inv
  simp only [mul_assoc]

theorem specialLinear_inner (g u : Matrix.SpecialLinearGroup n K) :
    specialLinear (Matrix.SpecialLinearGroup.toGL g) u = g * u * g⁻¹ := by
  apply Subtype.ext
  rfl

theorem toGL_specialLinear (g : (Matrix n n K)ˣ) (u : Matrix.SpecialLinearGroup n K) :
    Matrix.SpecialLinearGroup.toGL (specialLinear g u) =
      g * Matrix.SpecialLinearGroup.toGL u * g⁻¹ := by
  apply Units.ext
  rfl

end Feit.LinearMatrixConjugationR3
