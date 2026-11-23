import Feit.HeckeCoefficientChangeR13
import Feit.LaurentPrimeZeroR13

/-! Prime specializations detect zero in the actual universal Laurent Hecke
algebra. Its genuine basis comes from the existing universal input, and its
coordinate specialization is proved by HeckeCoefficientChangeR13. -/

noncomputable section
namespace Feit.HeckePrimeZeroR13
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2
open HeckeCoefficientChangeR13 LaurentPrimeZeroR13

theorem typeA_eq_zero_of_prime_specializations (hBasis : TypeABasisInput.{0})
    (n : ℕ) (hn : 1 ≤ n)
    (x : TypeA (LaurentPolynomial ℚ) n (LaurentPolynomial.T 1))
    (hx : ∀ (p : ℕ) (hp : Nat.Prime p),
      changeCoefficients (primeEval p hp) (CoxeterMatrix.A (n - 1))
        (fun _ => LaurentPolynomial.T 1) x = 0) : x = 0 := by
  let B := typeABasis hBasis (LaurentPolynomial ℚ) n hn
    (LaurentPolynomial.T 1) (LaurentPolynomial.isUnit_T 1)
  apply B.basis.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro w
  change B.basis.repr x w = 0
  apply eq_zero_of_prime_evaluations
  intro p hp
  have hc := typeA_change_repr hBasis (LaurentPolynomial ℚ) ℚ (primeEval p hp)
    n hn (LaurentPolynomial.T 1) (LaurentPolynomial.isUnit_T 1) x w
  rw [hx p hp, map_zero] at hc
  simpa only [Finsupp.zero_apply] using hc.symm

end Feit.HeckePrimeZeroR13
