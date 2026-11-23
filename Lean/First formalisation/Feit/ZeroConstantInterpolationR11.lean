import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The literal interpolation polynomial with an extra zero at the origin.
No completeness of a spectral family is needed. -/
noncomputable section
open scoped BigOperators
namespace Feit.ZeroConstantInterpolationR11
open Polynomial
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def selector (lambda : I → K) (i : I) : K[X] :=
  (C (lambda i)⁻¹ * X) *
    ∏ j ∈ Finset.univ.erase i, ((X - C (lambda j)) * C (lambda i - lambda j)⁻¹)

@[simp] theorem selector_eval_zero (lambda : I → K) (i : I) :
    (selector lambda i).eval 0 = 0 := by
  simp [selector]

theorem selector_eval_self (lambda : I → K) (hinj : Function.Injective lambda)
    (hne : ∀ i, lambda i ≠ 0) (i : I) :
    (selector lambda i).eval (lambda i) = 1 := by
  simp only [selector, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_sub]
  rw [inv_mul_cancel₀ (hne i), one_mul]
  apply Finset.prod_eq_one
  intro j hj
  apply mul_inv_cancel₀
  intro h
  exact (Finset.mem_erase.mp hj).1 (hinj (sub_eq_zero.mp h)).symm

theorem selector_eval_other (lambda : I → K) (i j : I) (hji : j ≠ i) :
    (selector lambda i).eval (lambda j) = 0 := by
  have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hz : (∏ k ∈ Finset.univ.erase i,
      ((X - C (lambda k)) * C (lambda i - lambda k)⁻¹ : K[X]).eval (lambda j)) = 0 := by
    apply Finset.prod_eq_zero hm
    simp
  simp only [Polynomial.eval_mul] at hz
  simp only [selector, Polynomial.eval_mul, Polynomial.eval_prod]
  rw [hz, mul_zero]

theorem selector_eval (lambda : I → K) (hinj : Function.Injective lambda)
    (hne : ∀ i, lambda i ≠ 0) (i j : I) :
    (selector lambda i).eval (lambda j) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [selector_eval_self lambda hinj hne]
  · rw [if_neg h]
    exact selector_eval_other lambda i j h

end Feit.ZeroConstantInterpolationR11
