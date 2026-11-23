import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

/-! Polynomial evaluation on a finite sum of actual orthogonal idempotents.
The zero constant term removes every complementary summand. -/
noncomputable section
open scoped BigOperators
namespace Feit.OrthogonalPolynomialEvaluationR11
open Polynomial
variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Fintype I] [DecidableEq I]

def spectralSum (lambda : I → K) (e : I → A) : A :=
  ∑ i, lambda i • e i

theorem mul_spectralSum (lambda : I → K) (e : I → A)
    (he : ∀ i j, e i * e j = if i = j then e i else 0) (i : I) :
    e i * spectralSum lambda e = lambda i • e i := by
  classical
  simp only [spectralSum, Finset.mul_sum, mul_smul_comm, he]
  simp

theorem mul_pow (f e : A) (lambda : K) (he : e * f = lambda • e) (n : ℕ) :
    e * f ^ n = lambda ^ n • e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, he, smul_smul, pow_succ]

theorem mul_aeval (f e : A) (lambda : K) (he : e * f = lambda • e)
    (p : K[X]) : e * aeval f p = p.eval lambda • e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, Polynomial.eval_add, hp, hq, add_smul]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_pow f e lambda he, smul_smul]

theorem aeval_of_constant_zero (lambda : I → K) (e : I → A)
    (he : ∀ i j, e i * e j = if i = j then e i else 0)
    (p : K[X]) (hp : p.coeff 0 = 0) :
    aeval (spectralSum lambda e) p = ∑ i, p.eval (lambda i) • e i := by
  obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr hp
  rw [map_mul, Polynomial.aeval_X]
  change (∑ i, lambda i • e i) * aeval (spectralSum lambda e) q = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,
    mul_aeval (spectralSum lambda e) (e i) (lambda i) (mul_spectralSum lambda e he i),
    smul_smul, Polynomial.eval_mul, Polynomial.eval_X]

end Feit.OrthogonalPolynomialEvaluationR11
